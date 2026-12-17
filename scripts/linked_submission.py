"""Read a submission from an immutable public GitHub snapshot."""

from dataclasses import dataclass
import hashlib
import json
import re
from urllib.error import HTTPError, URLError
from urllib.request import HTTPRedirectHandler, build_opener

URL = re.compile(
    r"https://github\.com/([A-Za-z0-9][A-Za-z0-9-]{0,38})/"
    r"([A-Za-z0-9_.-]{1,100})/(tree|blob)/([0-9a-fA-F]{40})"
    r"((?:/[A-Za-z0-9_.-]{1,200})*)/?"
)


class BadLink(ValueError):
    pass


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise BadLink("The public source must be available without a redirect.")


@dataclass(frozen=True)
class Snapshot:
    owner: str
    repository: str
    commit: str
    parts: tuple

    @classmethod
    def from_url(cls, url):
        match = URL.fullmatch(url)
        if not match:
            raise BadLink("Link to a public GitHub folder or submission.json at a full commit SHA.")
        owner, repository, kind, commit, path = match.groups()
        parts = tuple(path.strip("/").split("/")) if path else ()
        if repository in (".", "..") or any(p in (".", "..") for p in parts):
            raise BadLink("The GitHub link contains an invalid path.")
        if kind == "blob":
            if not parts or parts[-1] != "submission.json":
                raise BadLink("Link to the submission folder or its submission.json file.")
            parts = parts[:-1]
        if len(parts) > 20:
            raise BadLink("The submission folder path is too deep.")
        return cls(owner, repository, commit.lower(), parts)

    def manifest_url(self):
        return f"https://github.com/{self.owner}/{self.repository}/blob/{self.commit}/" + "/".join(
            (*self.parts, "submission.json")
        )

    def raw(self, name, limit):
        url = f"https://raw.githubusercontent.com/{self.owner}/{self.repository}/{self.commit}/" + "/".join(
            (*self.parts, name)
        )
        try:
            with build_opener(NoRedirect).open(url, timeout=12) as response:
                data = response.read(limit + 1)
        except (HTTPError, URLError, OSError) as error:
            raise BadLink(f"Could not read public {name} at the pinned commit.") from error
        if not data or len(data) > limit:
            raise BadLink(f"{name} is empty or exceeds the file size limit.")
        return data

    def manifest(self):
        raw = self.raw("submission.json", 256_000)
        try:
            data = json.loads(raw)
        except (ValueError, RecursionError) as error:
            raise BadLink("submission.json is not valid JSON.") from error
        if not isinstance(data, dict):
            raise BadLink("submission.json must contain one JSON object.")
        return data, hashlib.sha256(raw).hexdigest()

    def proof(self, digest, *, export=False):
        name = "proof.ndjson" if export else "Submission.lean"
        raw = self.raw(name, 950_000)
        if hashlib.sha256(raw).hexdigest() != digest:
            raise BadLink(f"{name} does not match proof_sha256 in submission.json.")
        try:
            return raw.decode("utf-8")
        except UnicodeError as error:
            raise BadLink(f"{name} must use UTF-8.") from error


def issue_snapshot(body):
    # Accept plain URLs and Markdown links. Other GitHub links in prose are
    # allowed, but two different commit-pinned submission links are ambiguous.
    options = set()
    rejected = False
    for raw in re.findall(r"https://github\.com/[^\s<>()`]+", body or ""):
        url = raw.rstrip(".,;")
        if URL.fullmatch(url):
            try:
                options.add(Snapshot.from_url(url))
            except BadLink:
                rejected = True
    if len(options) == 1:
        return options.pop()
    if len(options) > 1 or rejected:
        raise BadLink("Include exactly one pinned GitHub submission folder or manifest.")
    return None
