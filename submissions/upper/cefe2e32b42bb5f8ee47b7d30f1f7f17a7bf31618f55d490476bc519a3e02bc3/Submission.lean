import Hillclimb
import OAI.NumberTheory.ABC.Rational.Agreement
import OAI.NumberTheory.ABC.Rational.ResidualBounds
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
import OAI.NumberTheory.ABC.Effective.OneTarget
import OAI.NumberTheory.ABC.Effective.Rational.Deduction
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/- Adapted from openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1,Apache-2.0.
   The oai syntax expands to a pinned Lean identifier. -/
macro "oai[" m:ident "," x:ident "]":term => do
  let root := `OAI.NumberTheory.ABC
  return Lean.mkIdent (Lean.mkPrivateNameCore (root ++ m.getId) (root ++ x.getId))

macro "cc[" x:ident "]":term => do
  let r := `OAI.NumberTheory.ABC.Count
  return Lean.mkIdent (Lean.mkPrivateNameCore (r ++ `Concentration) (r ++ x.getId))

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)
variable {s p D:ℕ} {ε R K:ℝ}

private abbrev pairs (n:ℕ) := cc[both] n

private abbrev harm (n:ℕ) := cc[H] n

lemma sharpGeom {e:ℝ} (hR:0<R) (he:0<e) :
    μ R e*(μ R e+1)≤(R/e)^2 := by
  let x := e/R
  have hx:0<x := div_pos he hR
  have h:x/2≤Real.sinh (x/2) :=
    Real.self_le_sinh_iff.mpr (by positivity)
  rw [Real.sinh_eq] at h
  have ht := mul_le_mul_of_nonneg_right
    (show x≤Real.exp (x/2)-Real.exp (-(x/2)) by linarith only [h])
    (Real.exp_pos (x/2)).le
  rw [sub_mul,
    ← Real.exp_add,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    show x/2+x/2=x by ring] at ht
  have hpos:0<Real.exp x-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have h1:Real.exp (x/2)/(Real.exp x-1)≤x⁻¹ := by
    rw [div_le_iff₀ hpos,← div_eq_inv_mul,le_div_iff₀ hx]
    linarith only [ht]
  rw [← inv_div]
  change (Real.exp x-1)⁻¹*((Real.exp x-1)⁻¹+1)≤(x⁻¹)^2
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h1 2)
  rw [div_pow,← Real.exp_nat_mul,Nat.cast_ofNat,
    show (2:ℝ)*(x/2)=x by ring]
  field_simp
  ring

lemma inverseSquares (s:ℕ) :
    ∑ j∈cc[slots] s,((j.val:ℝ)^2)⁻¹≤1.644935 := by
  rw [cc[sum_slots] s (fun j => ((j:ℝ)^2)⁻¹)]
  have h := sum_le_hasSum (Ioo 0 s) (fun n _ => by positivity) hasSum_zeta_two
  simp only [one_div] at h
  exact h.trans (by linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2])

lemma varX (hp:0<p) (hR:0<R) :
    varianceProxy (pairs s) (energy p) (xWt p) R≤1.644935*R^2 := by
  rw [varianceProxy,show pairs s =
    (univ:Finset (Fin 2)) ×ˢ cc[slots] s from rfl,sum_product,Fin.sum_univ_two]
  simp only [xWt,energy,wt,ite_true,Fin.isValue,one_ne_zero,ite_false,
    zero_pow (by decide:2 ≠ 0),mul_zero,sum_const_zero,add_zero]
  rw [show 1.644935*R^2=R^2*1.644935 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inverseSquares s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw:0<(p:ℝ)^j.val := by positivity
  calc
    _≤(R/(j.val*(p:ℝ)^j.val))^2*((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (sharpGeom hR (mul_pos (cc[slot_pos] hj) hw)) (by positivity)
    _=_ := by rw [← mul_pow,← div_div,div_mul_cancel₀ _ hw.ne']; ring

section
variable [NeZero s] {M L:ℝ} {e:ℕ} {m:Exps s}

private abbrev tailE (u:Exps s) := oai[Count.Encoding,Count.tailPart] u

private def tick (ε:ℝ) (D e:ℕ) (m:Exps s):ℕ :=
  (if e=1 then m (0,0) else ⌊charge ε D e⌋₊-m (0,0))+1

private def goalX (ε D:ℝ) := (1/2-0.499*ε)*D

private structure Fault [NeZero s] (p:ℕ) (ε D L:ℝ) (e:ℕ) (m:Exps s):Prop where
  pos:0<e
  exactWeight:weight (powWt p e) m=e*D
  energy_le:weight (energy p) m≤L
  issue :
    if e=1 then weight (xWt p) m<goalX ε D
    else e*goalX ε D≤weight (xWt p) m∧(m (0,0):ℝ)<charge ε D e

variable {m':Exps s}

lemma indexLe (h:Fault p ε D L e m) (he:e ≠ 1) :
    m (0,0)≤⌊charge ε D e⌋₊ :=
  Nat.le_floor ((ite_eq_right he ▸ h.issue).2.le)

lemma tickInj (h:Fault p ε D L e m) (h':Fault p ε D L e m')
    (ht:tailE m=tailE m') (heq:tick ε D e m=tick ε D e m') :
    m=m' := by
  have h0:m (0,0)=m' (0,0) := by
    by_cases he:e=1
    · simpa [tick,he] using heq
    · simp [tick,he] at heq
      have := indexLe h he
      have := indexLe h' he
      omega
  unfold tailE at ht
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [oai[Count.Encoding,Count.weight_pow] m,oai[Count.Encoding,Count.weight_pow] m',ht,h0] at hw
  have h1:m (1,0)=m' (1,0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← oai[Count.Encoding,Count.reconstruct] m,← oai[Count.Encoding,Count.reconstruct] m']
  rw [ht,h0,h1]

private def codesFor (t z:ℝ):Finset ((_:ℕ) × ℕ) :=
  if z<0 then ({1}:Finset ℕ).sigma fun _ => Ioc 0 ⌊1*z^2/t⌋₊
  else (Ioc 0 ⌊2*z/t⌋₊).sigma fun e => Ioc 0 ⌊z-t*e/2⌋₊

lemma codeCard {t z:ℝ} (ht:0<t) :
    t*(codesFor t z).card≤1*z^2 := by
  unfold codesFor
  split
  · rw [card_sigma,sum_singleton,Nat.card_Ioc,Nat.sub_zero,mul_comm]
    exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  · rename_i hz
    have hz' := le_of_not_gt hz
    have h (n:ℕ) (hn:n≤⌊2*z/t⌋₊) :
        t*(∑ e∈Ioc 0 n,(⌊z-t*e/2⌋₊:ℝ))≤t*n*z-(t*n)^2/4 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have ha := (le_div_iff₀ ht).mp ((Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity)))
        have hf := Nat.floor_le (show 0≤z-t*(↑(n+1:ℕ))/2 by linarith only [ha])
        rw [sum_Ioc_succ_top (Nat.zero_le _)]
        rw [Nat.cast_succ] at hf ⊢
        linarith only [ih (by omega),mul_le_mul_of_nonneg_left hf ht.le,sq_nonneg t]
    rw [card_sigma,Nat.cast_sum]
    simp only [Nat.card_Ioc,Nat.sub_zero]
    exact (h _ le_rfl).trans (by linarith only [sq_nonneg (2*z-t*⌊2*z/t⌋₊),sq_nonneg z])

lemma signedCode (hb:Budget p s D (2*ε) K L M) (big:10^7≤ε*D)
    (lower:(1/2-0.248*ε)*D≤M)
    (h:Fault p ε D L e m) :
    ⟨e,tick ε D e m⟩∈codesFor (ε*D) (weight (xWt p) (tailE m)-M) := by
  let z := weight (xWt p) (tailE m)-M
  have ht:0<ε*D := by linarith only [big]
  have hi := h.issue
  rw [oai[Count.Encoding,Count.weight_x]] at hi
  change _∈codesFor (ε*D) z
  split at hi
  · rename_i he
    subst e
    unfold goalX at hi
    have hneg:(tick ε D 1 m:ℝ)+1/4*(ε*D)≤-z := by
      simp only [tick,ite_true,Nat.cast_add,Nat.cast_one,z]
      linarith only [hi,lower,big]
    have hz:z<0 := by linarith only [ht,hneg,Nat.cast_nonneg (α:=ℝ) (tick ε D 1 m)]
    rw [codesFor,ite_eq_left hz]
    refine mem_sigma.mpr ⟨mem_singleton_self _,mem_Ioc.mpr
      ⟨Nat.succ_pos _,Nat.le_floor ((le_div_iff₀ ht).mpr ?_)⟩⟩
    change (tick ε D 1 m:ℝ)*(ε*D)≤1*z^2
    linarith only [mul_le_mul_of_nonneg_right hneg ht.le,
      sq_nonneg (2*1*z+ε*D),sq_nonneg (ε*D)]
  · rename_i he
    have hbig:1000≤ε*D*e :=
      (show 1000≤ε*D by linarith only [big]).trans (le_mul_of_one_le_right ht.le (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold goalX at hx
    have hpos:(tick ε D e m:ℝ)+ε*D*e/2≤z := by
      rw [tick,ite_eq_right he,Nat.cast_add,Nat.cast_one,Nat.cast_sub (indexLe h he)]
      unfold charge at hf ⊢
      unfold z
      linarith only [hf,hx,hb.half,hbig]
    have hz:0≤z := by linarith only [hpos,hbig,Nat.cast_nonneg (α:=ℝ) (tick ε D e m)]
    rw [codesFor,ite_eq_right hz.not_gt]
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor ((le_div_iff₀ ht).mpr ?_)⟩,
      mem_Ioc.mpr ⟨Nat.succ_pos _,Nat.le_floor ?_⟩⟩
    · linarith only [hpos,Nat.cast_nonneg (α:=ℝ) (tick ε D e m)]
    · linarith only [hpos,hbig]

lemma faults (hp:0<p) (hb:Budget p s D (2*ε) K L M) (big:10^7≤ε*D)
    (lower:(1/2-0.248*ε)*D≤M) :
    ∃ B:Finset (ℕ × Exps s),
      (∀ e m,Fault p ε D L e m ↔ (e,m)∈B) ∧
      ε*D*B.card≤∑ x∈grid p s D L,1*(weight (xWt p) x-M)^2 := by
  let S := {q:ℕ × Exps s | Fault p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => codesFor (ε*D) (weight (xWt p) x-M)
  let enc (q:ℕ × Exps s):(_:Exps s) × (_:ℕ) × ℕ :=
    ⟨tailE q.2,q.1,tick ε D q.1 q.2⟩
  have henc:Set.MapsTo enc S codes := by
    rintro ⟨e,m⟩ (h:Fault p ε D L e m)
    exact mem_sigma.mpr ⟨oai[Count.Encoding,Count.tail_in_grid] hp hb h.energy_le,signedCode hb big lower h⟩
  have hinj:Set.InjOn enc S := by
    rintro ⟨e,m⟩ (h:Fault p ε D L e m) ⟨e',m'⟩ (h':Fault p ε D L e' m') heq
    simp only [enc,Sigma.mk.injEq,heq_eq_eq] at heq
    obtain ⟨ht,rfl,hmark⟩ := heq
    rw [tickInj h h' ht hmark]
  have hf:S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset,fun e m => by simp [S],?_⟩
  have hc:hf.toFinset.card≤codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have ht:0<ε*D := by linarith only [big]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) ht.le) ?_
  unfold codes
  rw [card_sigma,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun _ _ => codeCard ht
end

lemma shifted {M:ℝ} (hp:0<p) (hs:2≤s) (hR:0<R) (_hε:0<ε)
    (hbig:100≤ε*D)
    (hM:M=center (pairs s) (energy p) (xWt p) R)
    (hlo:(1/2-0.4140001*ε)*D≤M)
    (hhi:M≤(1/2-0.414*ε)*D)
    (hmargin:3*varianceProxy (pairs s) (energy p) (xWt p) R+(ε*D)^2/12
     <ε*D*(D-2*M)) :
    ∃ L,Budget p s D (2*ε) (6/16) L (M+ε*D/6) := by
  let V := varianceProxy (pairs s) (energy p) (xWt p) R
  change 3*V+_<_ at hmargin
  have hb (i:Slot s) (hi:i∈pairs s) (hp':0<xWt p i) :
      center (pairs s) (energy p) (xWt p) R≤box s D i*xWt p i := by
    have hwi:1≤xWt p i := by
      unfold xWt at *
      split
      · exact cc[wt_one_le] hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM,box_apply,ite_eq_right (cc[mem_both].mp hi).ne',Nat.cast_mul]
    have hs':(1:ℝ)≤s := by exact_mod_cast (show 1≤s from by omega)
    calc
      M≤D := by linarith only [hhi,hbig,Nat.cast_nonneg (α:=ℝ) D]
      _≤_ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  let y (i:Slot s) := wt p i-xWt p i
  have hy (i):0≤y i := by
    unfold y xWt
    split
    · simp
    · simpa using (show 0≤wt p i from cc[wt_nonneg] i)
  have hm := Tilt.mean (show (box s D).support ⊆ pairs s from cc[support_box]) hR (cc[energy_pos] hp) hy
  have hyc:center (pairs s) (energy p) y R=M := by
    unfold y center
    simp only [mul_sub,sum_sub_distrib]
    change center (pairs s) (energy p) (wt p) R-center (pairs s) (energy p) (xWt p) R=_
    rw [cc[center_twice],← hM]; ring
  have hyw (x:Exps s):weight y x=weight (wt p) x-weight (xWt p) x := by
    simp only [Finsupp.weight_apply,Finsupp.sum,y,nsmul_eq_mul,mul_sub,sum_sub_distrib]
  simp only [hyc,hyw] at hm
  have hv := Tilt.variance cc[support_box] hR (cc[energy_pos] hp) cc[xWt_nonneg] hb
  rw [← hM] at hv
  change ∑ x∈_,_*(_-V)≤_ at hv
  let g (x:Exps s) :=
    ε*D*(D-weight (wt p) x)-3/16*(16*(weight (xWt p) x-(M+ε*D/6))^2)
  have hg:0<∑ x∈Iic (box s D),mass (energy p) R x*g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤ε*D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤(3:ℝ)) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_pos ?_ ⟨_,mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx:0<mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x*hmargin
  obtain ⟨L,hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s*(D:ℝ)),⟨by linarith only [hbig],min_le_right ..,by linarith only [hlo,hbig],by linarith only [hhi,hbig],?_⟩⟩
  have hL := mul_pos (show (0:ℝ)<2 by norm_num) hL
  rw [mul_sum] at hL
  apply hL.trans_le
  change ∑ x∈grid p s D L,2*g x≤_
  rw [show (fun x:Exps s => 2*g x)=(fun x => 2*ε*D*(D-weight (wt p) x) -
    6/16*(16*(weight (xWt p) x-(M+ε*D/6))^2)) by funext; unfold g; ring]
  apply sum_le_sum_of_subset_of_nonpos
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(le_min_iff.mp (mem_filter.mp hx).2).1⟩
  · intro x hx hnot
    have hdeg:D<weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
      ⟨(mem_filter.mp hx).1,le_min (mem_filter.mp hx).2 ((cc[weight_energy_le] x).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
    exact sub_nonpos.mpr <| le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
      (by positivity)

lemma logLength (hs:10^10≤(s:ℝ)):22.8≤Real.log s := by
  have h := Real.log_le_log (by positivity:(0:ℝ)<2^33)
    (le_trans (by norm_num:(2:ℝ)^33≤10^10) hs)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_gt_d9]

theorem fund (hp:0<p) (hs:2≤s)
    (hε:0<ε) (hε':ε≤1/15) (hK:K=6/16)
    (hscale:0.05555≤ε∧10^10≤(s:ℝ))
    (hD:s^2*p^(s-1)≤D) :
    ∃ L M,Budget p s D (2*ε) K L M∧10^7≤ε*D ∧
      (1/2-0.248*ε)*D≤M := by
  have hs':1<(s:ℝ) := by exact_mod_cast hs
  have hp':1≤(p:ℝ) := Nat.one_le_cast.mpr hp
  have hD':0<(D:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround:10^7*(s*(p:ℝ)^(s-1))≤ε*D := by
    have hmin:10^7≤ε*s := by linarith only [mul_le_mul_of_nonneg hscale.1 hscale.2 (by norm_num) (Nat.cast_nonneg s)]
    have hDr:(s:ℝ)^2*(p:ℝ)^(s-1)≤(D:ℝ) := by exact_mod_cast hD
    linear_combination (s*(p:ℝ)^(s-1))*hmin+ε*hDr
  have hbig:10^7≤ε*D :=
    (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
      (one_le_pow₀ hp'))).trans hround
  have hH:0<harm s := (Real.log_pos hs').trans_le (cc[log_le_H] hs)
  let R := (1/2-0.414*ε)*D/harm s
  have hR:0<R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH:R*harm s=(1/2-0.414*ε)*D := div_mul_cancel₀ _ hH.ne'
  let M := center (pairs s) (energy p) (xWt p) R
  have hMu:M≤(1/2-0.414*ε)*D := hRH ▸ cc[center_upper] hp hR
  have hεD := mul_pos hε hD'
  have hlo:(1/2-0.4140001*ε)*D≤M := by
    have hl:(1/2-0.414*ε)*D≤M+s*(p:ℝ)^(s-1) := hRH ▸ cc[center_lower] hp hR
    linear_combination hl+hround/10^7

  have hsmall:R≤0.38*(ε*D) := by
    have hm := (mul_le_mul_of_nonneg_left
      ((logLength hscale.2).trans (cc[log_le_H] hs)) hR.le).trans_eq hRH
    linarith only [hm,mul_le_mul_of_nonneg_right hscale.1 hD'.le,hD']
  have hmargin:3*varianceProxy (pairs s) (energy p) (xWt p) R
     +(ε*D)^2/12<ε*D*(D-2*M) := by
    linarith only [varX (s:=s) hp hR,pow_le_pow_left₀ hR.le hsmall 2,
      mul_le_mul_of_nonneg_left hMu hεD.le,sq_pos_of_pos hεD]
  obtain ⟨L,h⟩ := shifted hp hs hR hε (by linarith only [hbig]) rfl hlo hMu hmargin
  rw [hK]
  exact ⟨L,_,h,hbig,by linarith only [hlo,hbig]⟩

theorem pack3 [NeZero s] (hp:0<p) (hs:2≤s)
    (hε:0<ε) (hε':ε≤1/15) (hK:K=3)
    (hscale:0.05555≤ε∧10^10≤(s:ℝ))
    (hD:s^2*p^(s-1)≤D) :
    ∃ (L:ℝ) (U:Finset (Exps s)) (B:Finset (ℕ × Exps s)),
      K*B.card<U.card ∧
      (∀ m∈U,Input p D L m) ∧
      (∀ e m,Fault p ε D L e m ↔ (e,m)∈B) := by
  obtain ⟨L,M,h,big,lower⟩ := fund (K := 2*K/16) hp hs hε hε'
    (by rw [hK]; norm_num) hscale hD
  obtain ⟨U,hU,huc⟩ := oai[Count.Encoding,Count.inputs] p s D L
  obtain ⟨B,hB,hbc⟩ := faults hp h big lower
  refine ⟨L,U,B,?_,hU,hB⟩
  have hεD:0<ε*D := by linarith only [big]
  have hk:0<K := by rw [hK]; norm_num
  apply lt_of_mul_lt_mul_left _ hεD.le
  rw [← mul_sum] at hbc
  have hg := h.gain
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at hg
  linear_combination K*hbc+(ε*D)*huc+hg/2

open MvPolynomial

section
variable [Fact p.Prime] [NeZero s] {R:Type} [CommRing R] {f:WP (Fin 2) s R} {D L:ℝ}

def Dual (p:ℕ) [Fact p.Prime] (ε D:ℝ) (f:WP (Fin 2) s R) :=
  Low (xWt p) (goalX ε D) f∧∀ e:ℕ,0<e→Low xBase (charge ε D e) (powX p e f)

variable [CharP R p]

lemma witness (hε:0<ε) (hD:0≤D)
    (hd:Homog (wt p) D f) (henergy:Deg (energy p) L f)
    (h:∀ e m,Fault p ε D L e m→(powX p e f).coeff m=0) :
    Dual p ε D f := by
  have hok (e) (he:0<e) (m) (hm:m∈(powX p e f).support) :
      ¬ (if e=1 then Finsupp.weight (xWt p) m<goalX ε D
        else e*goalX ε D≤Finsupp.weight (xWt p) m∧(m (0,0):ℝ)<charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he,oai[Count.Recipe,Count.homog_pow] hd e m hm,oai[Count.Recipe,Count.energy_pow] henergy e m hm,hbad⟩)
  have hx:Low (xWt p) (goalX ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx,fun e he m hm => ?_⟩
  change charge ε D e≤Finsupp.weight xBase m
  rw [oai[Count.Recipe,Count.xBase_eq]]
  by_cases he':e=1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [ite_eq_right he'] at this
    exact le_of_not_gt fun hbad => this ⟨oai[Count.Recipe,Count.low_pow] hx e m hm,hbad⟩

end

theorem recipe3 [Fact p.Prime] [NeZero s] {D K:ℝ} {T:ℕ}
    (hD:D=T*(p:ℝ)^(s-1)) (hscale:0.05555≤ε∧10^10≤(s:ℝ))
    (hs:2≤s) (hT:s^6≤T) (hε:0<ε) (hε':ε≤1/15) (hK:K=3) :
    ∃ (U:Finset (Fin 2 × Fin s →₀ ℕ)) (B:Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K*B.card<U.card ∧
      (∀ m∈U,Finsupp.weight (wt p) m=D) ∧
      ∀ {R:Type} [CommRing R] [CharP R p] (f:WP (Fin 2) s R),f.support ⊆ U →
        ∀ c:Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q∈B,(powX p q.1 (pull c f)).coeff q.2=0) →
          Dual p ε D (pull c f) := by
  let d := T*p^(s-1)
  have hDd:D=(d:ℝ) := by simp [d,hD]
  rw [hDd]
  have hd:s^2*p^(s-1)≤d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega:0<s) (by decide:2≤6)).trans hT)
  obtain ⟨L,U,B,hcount,hU,hB⟩ := pack3 (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U,B,hcount,fun m hm => (hU m hm).1,?_⟩
  intro R _ _ f hf c h
  refine witness hε (Nat.cast_nonneg _) ?_
    (show Deg (energy p) L (pull c f) from ?_) ?_
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e,m) ((hB e m).mp hbad)

end OAI.NumberTheory.ABC.Count

namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

theorem three {p s T:ℕ} [Fact p.Prime] [NeZero s] {K:Type}
    [Field K] [CharP K p] {ε D:ℝ} (hD:D=T*(p:ℝ)^(s-1))
    (hscale:0.05555≤ε∧10^10≤(s:ℝ)) (hs:2≤s) (hT:s^6≤T)
    (hε:0<ε) (hε':ε≤1/15)
    (c:Fin 3→Matrix (Fin 2) (Fin 2) (W p s K)) :
    ∃ f:WP (Fin 2) s K,f ≠ 0∧Homog (wt p) D f∧∀ i,Dual p ε D (pull (c i) f) := by
  obtain ⟨U,B,hcard,hU,hB⟩ := recipe3 (K := 3) hD hscale hs hT hε hε' rfl
  have h:Fintype.card (Fin 3 × B)<U.card := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact_mod_cast hcard
  let ℓ:Fin 3 × B→WP (Fin 2) s K →ₗ[K] K := fun (i,q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f,hf,hsupp,hkill⟩ := solve h ℓ
  exact ⟨f,hf,fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i,⟨q,hq⟩)⟩

end OAI.NumberTheory.ABC.Count

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Vanishing ABC.Count Filter

def Tight {p s:ℕ} [Fact p.Prime] [NeZero s] {R ι:Type} [CommRing R]
    (ε D:ℝ) (c:ι→Matrix (Fin 2) (Fin 2) (W p s R)) (f:WP (Fin 2) s R):Prop :=
  Deg (wt p) D f∧∀ i,
    Low (xWt p) ((1/2-ε)*D) (pull (c i) f) ∧
    ∀ e:ℕ,0<e→e<p →
      Low xBase ((((e:ℝ)-1)/2-1.999999*ε*e)*D) (powX p e (pull (c i) f))

def ShortLine:Prop :=
  ∀ {ε:ℝ} {s T:ℕ} [NeZero s],0<ε→ε≤1/30 →
    0.05555≤1.999998*ε∧10^10≤(s:ℝ)→2≤s→s^6+2≤T →
    ∀ᶠ p:ℕ in atTop,
      ∀ [Fact p.Prime] {K:Type} [Field K] [CharP K p] [PerfectRing K p]
        (c:Fin 3→Matrix (Fin 2) (Fin 2) (Witt.W p s K)),
        (∀ i,∃ d:Matrix (Fin 2) (Fin 2) (Witt.W p s K),c i*d=1) →
        ∀ x y:Witt.W p s K,W.base y ≠ 0 →
        (∀ i,W.base (c i 0 1)-W.base x/W.base y*W.base (c i 1 1) ≠ 0) →
        ∃ f,Tight ε (T*(p:ℝ)^(s-1)) c f∧waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Effective.Line

namespace OAI.NumberTheory.ABC.Effective.Line.Spec

open Specialize ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter

variable {K:Type} [Field K] {p s:ℕ} [Fact p.Prime] [NeZero s]
  {c:Fin 3→Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε:ℝ} {T:ℕ}

local notation "P" => (p^(s-1):ℕ)

section
local notation "Base" => Span.base (Fin 2) s K
local notation "R" => WP (Fin 2) s K
local notation "Y" => (X (1,0):R)

variable (c ε) in
def forms (B D:ℕ) (L:ℝ):Submodule K R where
  carrier := {f | Homog (wt p) B f∧Loss p ε D L c f}
  zero_mem' := ⟨Homog.zero,Loss.zero⟩
  add_mem' h g := ⟨h.1.add g.1,Loss.add h.2 g.2⟩
  smul_mem' a _ h := ⟨h.1.smul a,by rw [← C_mul']; exact Loss.mul_left h.2 _⟩

variable {B D:ℕ} {L:ℝ} {f:WP (Fin 2) s K}

omit [Fact p.Prime] in
lemma Y_base:Y∈Base :=
  ⟨X 1,rename_X _ _⟩

omit [Fact p.Prime] in
lemma Y_deg (r:ℕ):Homog (wt p) r (Y^r) := by
  have h:Homog (wt p) 1 Y := Homog.X (by simp [wt])
  simpa only [mul_one] using h.pow r

lemma product {l:List R} {n:ℕ} (hn:n≤l.length)
    (h:∀ g∈l,g∈forms c ε B D L) :
    l.prod∈forms c ε (l.length*B) (n*D) (n*L) := by
  constructor
  · clear hn n
    induction l with
    | nil =>
      rw [List.prod_nil,List.length_nil,zero_mul,Nat.cast_zero]
      exact Homog.one rfl
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons,List.length_cons,add_comm _ 1,add_mul,one_mul,Nat.cast_add]
      exact h.1.1.mul (ih h.2)
  · rw [Nat.cast_mul]
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2) hn

lemma pad {d:ℕ} (h:f∈forms c ε d D L) (hd:d≤B) :
    Y^B*f∈Submodule.span Base (forms c ε B D L:Set R) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm:Y^r*f∈forms c ε (d+r) D L := by
    refine ⟨?_,Loss.mul_left h.2 _⟩
    rw [Nat.cast_add,add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add,mul_assoc]
  exact Submodule.smul_mem _
    (⟨Y^d,pow_mem Y_base d⟩:Base) (Submodule.subset_span hm)

def slot (p:ℕ) (i:Fin 2 × Fin s) := p^i.2.val

omit [NeZero s] [Fact p.Prime] in
lemma slot_cast:(fun i:Fin 2 × Fin s => (slot p i:ℝ))=wt p :=
  funext fun _ => Nat.cast_pow _ _

lemma generator [CharP K p]
    (hc:∀ i,∃ d:Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K),c i*d=1)
    (hf:f∈forms c ε (T*P) ((T+2)*P) (L+P))
    (m:Fin 2 × Fin s →₀ ℕ) (hm:Finsupp.weight (wt p) m≤(p:ℝ)^(s-1))
    (j:Fin 2 × Fin s) :
    ∃ n:ℕ,Y^n*X j^(p^(s-1-j.2.val))*invDeriv p m f ∈
      forms c ε ((T+1)*P) ((T+2)*P) (L+2*P) := by
  refine ⟨Finsupp.weight (slot p) m,?_,?_⟩
  · have hpow:Homog (wt p) P ((X j:R)^(p^(s-1-j.2.val))) := by
      have hx:Homog (wt p) ((p:ℝ)^j.2.val) (X j:R) := Homog.X rfl
      have hh := hx.pow (p^(s-1-j.2.val))
      rw [Nat.cast_pow,← pow_add,Nat.sub_add_cancel (by omega)] at hh
      simpa only [Nat.cast_pow] using hh
    convert ((Y_deg _).mul hpow).mul (hf.1.invDeriv m) using 1
    rw [← ABC.Witt.weight_natCast,slot_cast]
    push_cast
    ring
  · exact Loss.mul_left ((hf.2.invDeriv hc m).mono (by push_cast; linarith only [hm])) _

lemma exists_base [CharP K p] [PerfectRing K p]
    (hs:Span.Identity (Fin 2) s T p)
    (hc:∀ i,∃ d:Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K),c i*d=1)
    (hf:f∈forms c ε (T*P) ((T+2)*P) (L+P)) (hne:f ≠ 0) :
    ∃ (n:ℕ) (g:R),let b := p^n*((T+2)*P)
      g ≠ 0∧g∈Base ∧
      g∈Submodule.span Base (forms c ε b b ((p:ℝ)^n*(L+2*P)):Set R) := by
  obtain ⟨n,g,hg,hgbase,hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul,Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n*((T+2)*P)
  refine ⟨n,Y^b*g,mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase,?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    Y^b*h∈Submodule.span Base (forms c ε b b ((p:ℝ)^n*(L+2*P)):Set R))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l,hl,hlo,hhi,rfl⟩
    have hp := product hlo hl
    rw [Nat.cast_pow] at hp
    exact pad hp (by
      unfold b
      rw [← mul_assoc,mul_comm _ (T+1),← mul_assoc,mul_comm _ (T+2)]
      exact Nat.mul_le_mul_right _ hhi)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [mul_add (Y^b)]
    exact Submodule.add_mem _ hx hy
  · intro a _ _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

lemma nonvanishing_of_base
    (z:Fin 2→ABC.Witt.W p s K) (hz:W.base (z 1) ≠ 0)
    (ha:∀ i,W.base (c i 0 1) -
      W.base (z 0)/W.base (z 1)*W.base (c i 1 1) ≠ 0)
    (hne:f ≠ 0) (hf:f∈Base)
    (hspan:f∈Submodule.span Base (forms c ε B D L:Set R)) :
    ∃ g∈forms c ε B D L,waeval z g ≠ 0 := by
  refine Division.specialization (i := fun i => (i,0)) (B := B)
    (by simp) (slot p) (by simp [slot]) _ hz ?_ ?_ hne hf hspan
  · rw [slot_cast]
    exact fun _ h => h.1
  · exact fun _ h => ⟨homo_step h.1,loss_step ha h.2⟩
end

lemma sharpRestore {R ι:Type} [Field R] {p s:ℕ} [NeZero s] [Fact p.Prime]
    [CharP R p] [PerfectRing R p] {ε T:ℝ} (h:6000000*(s:ℝ)≤ε*T)
    {c:ι→Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc:∀ i,∃ d:Matrix (Fin 2) (Fin 2) (W p s R),c i*d=1)
    {n:ℕ} {f:WP (Fin 2) s R}
    (hd:Deg (wt p) ((p:ℝ)^n*(T*(p:ℝ)^(s-1))) f)
    (hf:Loss p (2*(1.999998*ε)) ((p:ℝ)^n*(T*(p:ℝ)^(s-1)))
      ((p:ℝ)^n*(-(1.999998*ε*(T*(p:ℝ)^(s-1)))/s+2*(p:ℝ)^(s-1))) c f)
    {x:Fin 2→W p s R} (hx:waeval x f ≠ 0) :
    ∃ g,Tight ε (T*(p:ℝ)^(s-1)) c g∧waeval x g ≠ 0 := by
  obtain ⟨g,hd',hg,hx'⟩ := oai[Effective.Line.DegreeRestoration,Effective.Line.descend] hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) hx
  refine ⟨g,⟨hd',fun i => ⟨(hg i).1.mono ?_,fun e he hep => ((hg i).2 e he hep).mono ?_⟩⟩,hx'⟩
  · have hs:1≤(s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    have hn:-(1.999998*ε*(T*(p:ℝ)^(s-1)))/s≤0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [mul_le_mul_of_nonneg_right (show 0≤ε*T by linarith only [h,hs]) (show 0≤(p:ℝ)^(s-1) by positivity)]) (by positivity)
    have hp:0≤(p:ℝ)^(s-1) := by positivity
    linarith only [mul_le_mul_of_nonneg_right h hp,mul_le_mul_of_nonneg_right hs hp,hp,hn]
  · rw [mul_add,mul_add,mul_assoc (e:ℝ) (s:ℝ),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne s))]
    linarith only [mul_le_mul_of_nonneg_right h
      (show 0≤(e:ℝ)*(p:ℝ)^(s-1) by positivity)]

lemma conclude [CharP K p] [PerfectRing K p]
    (span:Span.Identity (Fin 2) s T p)
    (hε:0<ε) (hε':ε≤1/30)
    (hlog:0.05555≤1.999998*ε∧10^10≤(s:ℝ)) (hs:2≤s) (hT:s^6≤T)
    (hc:∀ i,∃ d:Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K),c i*d=1)
    (z:Fin 2→ABC.Witt.W p s K) (hz:W.base (z 1) ≠ 0)
    (ha:∀ i,W.base (c i 0 1) -
      W.base (z 0)/W.base (z 1)*W.base (c i 1 1) ≠ 0) :
    ∃ g,Tight ε (↑(T+2:ℕ)*(p:ℝ)^(s-1)) c g∧waeval z g ≠ 0 := by
  have hcast:((T*P:ℕ):ℝ)=T*(p:ℝ)^(s-1) := by simp
  have hpos:0<1.999998*ε := by positivity
  have hle:1.999998*ε≤1/15 := by linarith only [hε']
  obtain ⟨q,hq,hhomog,hstrong⟩ :=
    three hcast hlog hs hT hpos hle c
  let A := 1.999998*ε
  let d := (T+2)*P
  let L := -(A*d)/s
  have hforms:q∈forms c (2*A) (T*P) d (L+P) := by
    refine ⟨hhomog,fun i => ⟨(hstrong i).1.mono ?_,fun e he hep => ((hstrong i).2 e he).mono ?_⟩⟩
    · have hsmall:A*d/s≤0.001*A*d := by
        rw [div_le_iff₀ (by positivity:0<(s:ℝ))]
        linarith only [mul_le_mul_of_nonneg_left hlog.2 (show 0≤A*d by unfold A; positivity),
          show 0≤A*d by unfold A; positivity]
      unfold L
      rw [neg_div]
      unfold goalX
      unfold d A at *
      push_cast at hsmall ⊢
      linarith only [hsmall,show 0≤ε*(p:ℝ)^(s-1) by positivity]
    · unfold L charge
      rw [mul_add,mul_assoc (e:ℝ) (s:ℝ),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne s))]
      unfold d A
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hlog.2
        (show 0≤(e:ℝ)*(p:ℝ)^(s-1) by positivity),
        show 0≤(e:ℝ)*(p:ℝ)^(s-1) by positivity,show 0≤(p:ℝ)^(s-1) by positivity,
        show 0≤ε*(e:ℝ)*(p:ℝ)^(s-1) by positivity]
  obtain ⟨n,g,hne,hb,hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g',⟨hg,hl⟩,heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hnum:6000000*(s:ℝ)≤ε*(T+2:ℕ) := calc
    _≤(ε*(s:ℝ))*s := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg hlog.1 hlog.2 (by norm_num) (Nat.cast_nonneg s)]) (by positivity)
    _≤_ := by
      rw [mul_assoc,← sq]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by decide:2≤6))
        (hT.trans (Nat.le_add_right T 2))
  apply sharpRestore (n := n) hnum hc _ _ heval
  · simpa only [Nat.cast_mul,Nat.cast_pow] using hg.deg
  · simpa only [L,d,A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hl

theorem reduction
    (span:∀ s T:ℕ,∀ [NeZero s],
      ∀ᶠ p in atTop,Span.Identity (Fin 2) s T p)
    :
    ShortLine := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T,rfl⟩:∃ t,T=t+2 := ⟨T-2,by omega⟩
  filter_upwards [span s T] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact conclude hp hε hε' hlog hs (by omega) hc ![x,y] hy ha

end OAI.NumberTheory.ABC.Effective.Line.Spec

namespace OAI.NumberTheory.ABC.Effective.Line

theorem shortLine:ShortLine := by
  refine Spec.reduction ?_
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.Effective.Line

namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Residual MvPolynomial
open OAI.NumberTheory.ABC.Effective
variable {p s T:ℕ} {ε ρ:ℝ} {σ:Type} {E:ℕ}

theorem jetPowers (h:s*ρ≤0.000001*ε) (i:Fin E) :
    let D := T*(p:ℝ)^(s-1)
    (powers p s ε T i:ℝ) ≤
      max 0 ((((powIdx i:ℝ)-1)/2-1.999999*ε*powIdx i)*D -
        (powIdx i*(s:ℝ))*(ρ*D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i:ℝ)-1)/2-2*ε*powIdx i
  by_cases hrate:0≤T*rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul,Nat.cast_pow]
    calc
      _≤(p:ℝ)^(s-1)*(T*rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _=rate*D := by dsimp only [D]; ring
      _≤_ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0≤powIdx i*D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one),mul_zero,Nat.cast_zero]
    exact le_max_left _ _

variable [Fact p.Prime] [NeZero s]

theorem jetExact (stability:StabilityLemma)
    (F:Form σ E) (hp:E<p) (h:s*ρ≤0.000001*ε)
    {f:WP (Fin 2) s (ZMod p)}
    (hf:Line.Tight (p := p) ε (T*(p:ℝ)^(s-1)) fromDir f)
    (ℓ:Fin 3) (z:σ→W p s (ZMod p))
    (hz:WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ*(T*(p:ℝ)^(s-1)))
      (common F f)
      ((∏ i,evalU p s (F.g ℓ i)^quota ε T i)*rep F ε ρ T f ℓ) := by
  have eq (i:Fin E) :
      evalU p s (F.g ℓ i)^quota ε T i =
        (W.base (digitW p s (F.g ℓ i)))^powers p s ε T i := by
    rw [powers,pow_mul,oai[Rational.Agreement,Rational.Representatives.base_digitW_pow]]
  rw [Finset.prod_congr rfl (fun i _ => eq i),← oai[Rational.Agreement,Rational.Representatives.adapted_eq] F f ℓ,rep,inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i:Fin E):powIdx i<p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (jetPowers h)

end OAI.NumberTheory.ABC.Rational.Representatives

namespace OAI.NumberTheory.ABC.Rational

def β:ℝ := 0.02777777
lemma βpos:0<β := by unfold β; norm_num
lemma βle:β≤1/30 := by unfold β; norm_num
lemma βhalf:β≤1/2 := βle.trans (by norm_num)

structure Length (P:Param) where
  tiny:P.eps=1/1000000000
  s:ℕ
  s_lower:10^10≤(s:ℝ)
  fit:(s:ℝ)^3≤P.k

namespace Length
variable {P:Param} (w:Length P)

def rho:ℝ := 1/(w.s:ℝ)^3

def J (T:ℕ):ℕ := ⌊w.rho*T⌋₊

lemma s_pos:0<(w.s:ℝ) := lt_of_lt_of_le (by norm_num) w.s_lower

lemma one_le_s:1≤(w.s:ℝ) := le_trans (by norm_num) w.s_lower

lemma s_mul:10≤P.eps*w.s := by rw [w.tiny]; linarith only [w.s_lower]

lemma rho_pos:0<w.rho := one_div_pos.mpr (pow_pos w.s_pos _)

lemma rho_small:w.s*w.rho≤P.eps/1000 := by
  unfold rho
  rw [mul_one_div,div_le_div_iff₀ (pow_pos w.s_pos _) (by norm_num)]
  rw [w.tiny]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) w.s_lower 2) w.s_pos.le
  linarith only [h,w.s_pos]

lemma rho_le:w.rho≤P.eps/1000 :=
  (le_mul_of_one_le_left w.rho_pos.le w.one_le_s).trans w.rho_small

end Length
end OAI.NumberTheory.ABC.Rational

namespace OAI.NumberTheory.ABC.Rational.Probes

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

variable {P:Param} (w:Length P)

lemma J_lo (T:ℕ):T≤P.k*(w.J T+1) := by
  have h := (Nat.lt_floor_add_one (w.rho*T)).le
  change 1/(w.s:ℝ)^3*T≤(w.J T:ℝ)+1 at h
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀' (pow_pos w.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right w.fit (by positivity))

lemma J_hi (T:ℕ):w.J T≤T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [w.rho_le,P.ele]

lemma k_bound (P:Param):10≤P.k := by exact_mod_cast ten_le_k P

variable (c:P.Code) {T:ℕ}

lemma L_hi (hT:P.k^2≤T) (ℓ) :
    (digitForm c).L β T (w.J T) ℓ+1≤P.k^2*T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := w.J T) (digitForm c) βpos.le (T_pos P hT) ℓ
  calc
    _≤((digitForm c).mu β ℓ+3)*T := by
      linarith only [hb,(Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) ((digitForm c).degH β T (w.J T) ℓ)]
    _≤_ := by
      gcongr
      exact (add_le_add_left (mu_le (digitForm c) βhalf ℓ) _).trans
        (by exact_mod_cast K_rough c)

lemma ratio (hT:P.k^2≤T) :
    card ((digitForm c).Row β T (w.J T)) ≤
      P.k^(1+3*card P.Axis)*card (Mon P.Axis (w.J T)) := by
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _≤∑ _:Fin 3,
          (P.k^3)^(card P.Axis)*card (Mon P.Axis (w.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ,mul_assoc]
      exact (L_hi w c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo w T))
    _≤_ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
        pow_add,pow_one,pow_mul,mul_assoc P.k]
      gcongr
      omega

open Real

structure Dim (T:ℕ):Prop where
  row:card ((digitForm c).Row β T (w.J T))≤T^(P.k^5)
  col:card (Mon P.Axis (w.J T))≤T^(P.k^5)
  aspect:log (card ((digitForm c).Row β T (w.J T))) ≤
    (P.k:ℝ)^5+log (card (Mon P.Axis (w.J T)))

lemma shortFits (hT:P.k^2≤T):Dim w c T := by
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := oai[Rational.ProbesDimensions,Rational.Probes.axis_margin] P
  have he:P.k^3≤P.k^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col:card (Mon P.Axis (w.J T))≤T^(2*card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have:2≤T := by omega
    nlinarith only [this,J_hi w T]
  have rat := ratio w c hT
  constructor
  · apply rat.trans
    calc
      _≤T^(1+3*card P.Axis)*T^(2*card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _≤_ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'),log_pow]
    gcongr
    calc
      _≤(1+3*card P.Axis:ℕ)*(P.k:ℝ) := by
        gcongr; exact log_le_self hk'.le
      _≤_ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))

end OAI.NumberTheory.ABC.Rational.Probes

namespace OAI.NumberTheory.ABC.Rational.Probes
open Real
variable {E T J:ℕ} {δ:ℝ}

lemma remainTwo (hd:0≤δ) (hJ:3*(J:ℝ)+1≤δ*T) (x:Fin E) :
    T*(((1/2)-2*β-δ)*powIdx x-(1/2))≤remain β T J x := by
  have hu:(quota β T x:ℝ)≤(remain β T J x:ℝ)+3*J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota β T x≤remain β T J x+3*J)
  unfold quota at hu
  linear_combination hu+hJ+δ*T*((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
   +(Nat.lt_floor_add_one ((T:ℝ)*(((powIdx x:ℝ)-1)/2-2*β*powIdx x))).le

lemma Factors.logTwo {n:ℕ} (G:Factors E n)
    (hd:0≤δ) (hJ:3*(J:ℝ)+1≤δ*T)
    (hn:0<n) (hE:1/(E:ℝ)≤2*δ) :
    T*((1/2-2*β-2*δ)*log n-log (radical n)/2)
     ≤log (G.divisor β T J) := by
  have hover:∑ x,log (G.g x)≤log (radical n)+log n*(2*δ) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n:ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _≤T*((1/2-2*β-δ)*log n-1/2*∑ x,log (G.g x)) := by
      linear_combination (T:ℝ)/2*hover
    _=∑ x,(T*((1/2-2*β-δ)*powIdx x-1/2))*log (G.g x) := by
      rw [← G.sum_log,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _≤_ := by
      rw [Factors.divisor,G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remainTwo hd hJ x) (G.log_nonneg x))

end OAI.NumberTheory.ABC.Rational.Probes

namespace OAI.NumberTheory.ABC.Rational.Probes
open Real
variable (P:Param) (t:Triple)

lemma step_hi (bad:(P.k:ℝ)^3≤t.H):P.k≤step P t := by
  apply (le_div_iff₀ (k_pos P)).mpr
  rw [← sq]
  exact (pow_le_pow_right₀ P.one_le_k (by decide:2≤(3:ℕ))).trans bad

lemma eps_hi (bad:(P.k:ℝ)^3≤t.H):100≤P.eps*step P t :=
  (hundred_le_eps_mul_k P).trans (mul_le_mul_of_nonneg_left (step_hi P t bad) P.epos.le)

namespace Record
variable {P t} (r:Record P t)

lemma smallHeight (bad:(P.k:ℝ)^3≤t.H) (i) :
    |(r.z i:ℝ)|≤exp (2*t.H/P.k) := by
  have hs:1≤step P t := P.one_le_k.trans (step_hi P t bad)
  have he:2≤exp (step P t) := by linarith only [hs,add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc,← step,two_mul,exp_add]
  nlinarith only [he]

end Record

end OAI.NumberTheory.ABC.Rational.Probes

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Record
open Real

variable {P:Param} {t:Triple} (r:Record P t)

lemma cost_all (ℓ) :
    (digitForm r.c).mu β ℓ*step P t≤t.H+P.eps*t.H :=
  (mul_le_mul_of_nonneg_right (mu_le _ βhalf ℓ) (step_pos P t).le).trans (oai[Rational.ProbesArch,Rational.Probes.Record.cost_global] r)

lemma cost_first :
    (digitForm r.c).mu β 0*step P t ≤
      (t.H+log t.a)/2+β*(t.H-log t.a)+P.eps*t.H := by

  have ha := oai[Rational.ProbesArch,Rational.Probes.Record.cost_entry] r 0
  change _≤log t.a+_ at ha
  have hp := P.epos
  have hb := βpos
  have hp':0≤1/2-β := sub_nonneg.mpr βhalf
  rw [Form.mu,ite_eq_left rfl]
  linear_combination (1/2+β)*(oai[Rational.ProbesArch,Rational.Probes.Record.cost_global] r)+(1/2-β)*ha

lemma pay_errors (bad:(P.k:ℝ)^3≤t.H) (ℓ) :
    (step P t+3)*((digitForm r.c).mu β ℓ+2) ≤
      (digitForm r.c).mu β ℓ*step P t+2*P.eps*t.H := by
  have hp := P.epos

  have h₁:2*step P t+6≤P.eps*t.H := by
    have ha:1≤step P t := P.one_le_k.trans (step_hi P t bad)
    have hb:8*step P t≤P.eps*t.H := by
      conv_rhs => rw [← k_step P t,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num:(8:ℝ)≤100).trans (hundred_le_eps_mul_k P)) (step_pos P t).le
    linarith only [ha,hb]
  have h₃:3*(digitForm r.c).mu β ℓ≤P.eps*t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) βpos.le ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps/2*r.cost_all ℓ +
      (digitForm r.c).mu β ℓ/2*((by norm_num:(6:ℝ)≤100).trans (eps_hi P t bad)) +
      P.eps*t.H/2*((eps_le_half P).trans (by norm_num:(1:ℝ)/2≤1))
  linear_combination h₁+h₃

lemma arch_allHeight (bad:(P.k:ℝ)^3≤t.H) {T J:ℕ} (hT:0<T) (ℓ i j) :
    |((digitForm r.c).S β T J r.z ℓ i j:ℝ)|≤exp (3*(T*t.H)) := by
  refine (abs_S_le _ βpos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T:ℝ),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad ℓ).trans ?_) (by positivity)
  have hH := t.H_pos
  linear_combination r.cost_all ℓ+3*t.H*eps_le_half P+(1/2)*t.H_pos.le

lemma arch_firstHeight (bad:(P.k:ℝ)^3≤t.H) {T J:ℕ} (hT:0<T) (i j) :
    |((digitForm r.c).S β T J r.z 0 i j:ℝ)| ≤
      exp (T*((t.H+log t.a)/2+β*(t.H-log t.a)+3*P.eps*t.H)) := by
  refine (abs_S_le _ βpos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T:ℝ)]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad 0).trans ?_) (by positivity)
  linear_combination r.cost_first

end Record

end OAI.NumberTheory.ABC.Rational.Probes

namespace OAI.NumberTheory.ABC.Rational

open Real Probes

variable (t:Triple)

variable {t} {P:Param}

lemma second_large (bad:(P.k:ℝ)^3≤t.H):t.H≤log t.b+P.eps*t.H := by
  calc
    _≤log (t.b*2) := by
      have hab:t.c≤t.b*2 := by rw [← t.add,mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _=log t.b+log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _≤_ := by
      have h:100≤P.eps*t.H :=
        (eps_hi P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num:(0:ℝ)≤2)).trans ((by norm_num:(2:ℝ)≤100).trans h))

variable (w:Length P)

lemma gain (low:t.R≤2/3*t.H) (bad:(P.k:ℝ)^3≤t.H) :
    (t.H+log t.a)/2+β*(t.H-log t.a)+3*P.eps*t.H+1/w.s*t.H ≤
      (1/2-2*β-2*P.eps)*(∑ ℓ,log (t.val ℓ))-t.R/2 := by
  rw [Fin.sum_univ_three]
  change _≤(1/2-2*β-2*P.eps)*(log t.a+log t.b+t.H)-t.R/2
  have hs:1/w.s≤P.eps/10 := by
    rw [div_le_iff₀ w.s_pos]
    linarith only [w.s_mul]
  have ha := entry_le t 0
  change log t.a≤t.H at ha
  have hb := second_large bad
  have hcost := mul_le_mul_of_nonneg_right hs t.H_pos.le
  rw [w.tiny] at hb hcost ⊢
  unfold β
  linarith only [ha,hb,hcost,low,t.H_pos]

variable (r:Record P t) {T:ℕ}

lemma per_entry (hT:P.k^2≤T) (ℓ) :
    T*((1/2-2*β-2*P.eps)*log (t.val ℓ)-log (radical (t.val ℓ))/2) ≤
      log ((r.factor ℓ).divisor β T (w.J T)) := by
  have hp := P.epos
  have hJ:3*(w.J T:ℝ)+1≤P.eps*T := by
    have j:(w.J T:ℝ)≤w.rho*T := Nat.floor_le (mul_nonneg w.rho_pos.le (by positivity))
    have jt:100≤P.eps*T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j,jt,mul_le_mul_of_nonneg_right w.rho_le (Nat.cast_nonneg T)]
  have hE:1/(P.E:ℝ)≤2*P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h:3≤P.eps*P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  exact (r.factor ℓ).logTwo hp.le hJ (entry_pos t ℓ) hE

lemma Probes.Record.goodThird (low:t.R≤2/3*t.H) (bad:(P.k:ℝ)^3≤t.H) (hT:P.k^2≤T) :
    GoodProbe (1/(w.s:ℝ)*(T*t.H)) (T*t.H)
      ((digitForm r.c).S β T (w.J T) r.z) := by
  refine ⟨r.arch_allHeight bad (T_pos P hT),?_,?_⟩
  ·
    refine ⟨fun ℓ => (r.factor ℓ).divisor β T (w.J T),
      fun ℓ => (r.factor ℓ).divisor_pos,?_,?_,?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow βpos.le)
        ((r.factor j).divisor_dvd_pow βpos.le) ((oai[Rational.ProbesMain,Rational.entries_pairwise] t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_firstHeight bad (T_pos P hT) i j).trans
      rw [exp_le_exp,le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry w r hT ℓ))
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,oai[Rational.ProbesMain,Rational.sum_log_rad] t]
      linear_combination (T:ℝ)*gain w low bad
  ·
    intro ℓ h i j k
    rw [Form.S_apply,Form.S_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h),mul_zero]
    · rw [zero_mul]

end OAI.NumberTheory.ABC.Rational

namespace OAI.NumberTheory.ABC.Effective.Rational
open ABC ABC.Rational Probes NumberField Filter
open ABC.Witt (W)
open Real (exp log)

open Real

lemma fixed (n:ℕ) (hn:15*10^2999*10002≤2^n) :
    ∃ s k:ℕ,10^10≤(s:ℝ)∧(∃ m:ℕ,k=2^m) ∧
      exp ((s:ℝ)^300)≤k∧k^10002≤2^(2^n) := by
  obtain ⟨m,hm⟩:∃ m:ℕ,m=15*10^2999 := ⟨_,rfl⟩
  refine ⟨10^10,2^m,by norm_num,⟨m,rfl⟩,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,
      ← le_log_iff_exp_le (by positivity),log_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg m))
    rw [hm,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,← pow_mul,
      show 10*300=2999+1 from rfl,pow_succ,mul_comm (15:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [hm]
    exact hn

lemma absorb (k u v n c:ℕ) (k2:1<k) (h:u<v) (hv:k^v≤2^(2^n))
    (hc:Hillclimb.tower 4 n≤c):2^(2*2^(k^u))≤c := by
  refine le_trans ?_ hc
  simp only [Hillclimb.tower,← pow_succ' 2]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_right k2 h).trans_le hv)

lemma heightX (k n c:ℕ) (hk:2000≤(k:ℝ))
    (hfit:k^10002≤2^(2^n)) (hc:Hillclimb.tower 4 n≤c) :
    ∃ X:ℝ,exp ((k:ℝ)^10000)≤X∧log c=X^1000 := by
  let D := 2^(k^10001)
  have k2:1<k := by exact_mod_cast (by linarith only [hk]:1<(k:ℝ))
  have hpow:2^(2*D)≤c :=
    absorb k 10001 10002 n c k2 (by decide) hfit hc
  have h2:(1:ℝ)/2≤log 2 := by linarith only [Real.log_two_gt_d9]
  have dpos:(0:ℝ)<D := by unfold D; positivity
  have hh:(D:ℝ)≤log c := by
    have hp:(2:ℝ)^(2*D)≤(c:ℝ) := by exact_mod_cast hpow
    have he := log_le_log (by positivity) hp
    rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
    linarith only [he,mul_le_mul_of_nonneg_left h2 dpos.le]
  have bound:(k:ℝ)^10001/2≤log (log c) := by
    refine le_trans ?_ (log_le_log dpos hh)
    unfold D
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow]
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left h2 (show 0≤(k:ℝ)^10001 by positivity)
  refine ⟨exp (log (log c)/1000),exp_le_exp.mpr ?_,?_⟩
  · rw [le_div_iff₀ (by norm_num:(0:ℝ)<1000)]
    refine le_trans ?_ bound
    rw [le_div_iff₀ (by norm_num:(0:ℝ)<2),mul_assoc,pow_succ (k:ℝ) 10000]
    exact mul_le_mul_of_nonneg_left ((by norm_num:(1000:ℝ)*2≤2000).trans hk)
      (by positivity)
  · rw [← exp_nat_mul,Nat.cast_ofNat,
      show (1000:ℝ)*(log (log c)/1000)=log (log c) by ring,exp_log (dpos.trans_le hh)]

lemma prepare (n:ℕ) (hn:15*10^2999*10002≤2^n) (t:Triple) (hc:Hillclimb.tower 4 n≤t.c) :
    ∃ P:Params,P.H=t.H := by
  obtain ⟨s,k,hs,ki,hk,hf⟩ := fixed n hn
  have h1:1≤(s:ℝ) := by linarith only [hs]
  have he (x:ℝ):x≤exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  have s4:(s:ℝ)^4≤k :=
    (pow_le_pow_right₀ h1 (by decide:4≤300)).trans ((he _).trans hk)
  have kbig:2000≤(k:ℝ) :=
    (by linarith only [hs]:2000≤(s:ℝ)).trans
      ((le_self_pow₀ h1 (by decide:4 ≠ 0)).trans s4)
  obtain ⟨X,hX,hH⟩ := heightX k n t.c kbig hf hc
  change t.H=X^1000 at hH
  have k1:1≤(k:ℝ) := by linarith only [kbig]
  have kX:(k:ℝ)≤X :=
    (le_self_pow₀ k1 (by decide:10000 ≠ 0)).trans ((he _).trans hX)
  have XH:X≤t.H := hH.symm ▸ le_self_pow₀ (k1.trans kX) (by decide)
  obtain ⟨q,T,qlo,qhi,teq⟩ :=
    oai[Effective.Rational.ParameterChoice,Effective.Rational.degree] k (by linarith only [hs]) (s4.trans (kX.trans XH))
  exact ⟨⟨s,k,t.H,X,q,T,hs,ki,hk,hX,hH,qlo,qhi,teq⟩,rfl⟩

lemma reduce_triples (n:ℕ)
    (rule:∀ t:Triple,Hillclimb.tower 4 n≤t.c→t.R≤2/3*t.H→False) :
    Hillclimb.IsUpperBound (Hillclimb.tower 4 n) := by
  intro a b c ha hb hab hc hq
  by_contra! hlarge
  obtain ⟨t,rfl,ab⟩ := reorder ha hb hab hc
  apply rule t hlarge.le
  rw [← ab] at hq
  let r := Hillclimb.radical (t.a*t.b*t.c)
  have rpos:0<r := by
    unfold r Hillclimb.radical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqr:(r:ℝ)^3≤(t.c:ℝ)^2 := by exact_mod_cast hq
  have hl := log_le_log (by positivity:(0:ℝ)<(r:ℝ)^3) hqr
  rw [log_pow,log_pow] at hl
  change log r≤2/3*log t.c
  push_cast at hl
  linarith only [hl]

structure Setup extends Params where
  t:Triple
  H_target:H=t.H
  deficit:t.R≤2/3*t.H

namespace Setup
variable (C:Setup)

lemma manyDigits (s k m:ℕ) (hs:10^10≤(s:ℝ))
    (hk:exp ((s:ℝ)^300)≤k) (hm:(m:ℝ)*10≤(s:ℝ)^2) :
    ((↑(s^m:ℕ):ℝ))^10≤k := by
  have hs1:1≤(s:ℝ) := by linarith only [hs]
  have hp:0<(s:ℝ) := by linarith only [hs]
  refine le_trans ?_ hk
  rw [Nat.cast_pow,← pow_mul,← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg hm (log_le_self hp.le) (by positivity) hp.le).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ hs1 (by decide)

def param:Param where
  eps := 1/1000000000
  s := C.s^2000000000
  k := C.k
  epos := by norm_num
  ele := by norm_num
  sbig := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    have h := ABC.Count.logLength C.s_lo
    linarith only [h]
  klim := manyDigits C.s C.k _ C.s_lo C.k_lo (by push_cast; linarith only [pow_le_pow_left₀ (by norm_num) C.s_lo 2])

def w:Length C.param :=
  ⟨rfl,C.s,C.s_lo,(pow_le_pow_right₀ C.one_le_s (by decide:3≤300)).trans C.s_pow⟩

lemma bad:(C.k:ℝ)^3≤C.t.H := by
  rw [← C.H_target]
  refine le_trans ?_ (C.k_pow_le.trans C.X_le_H)
  exact pow_le_pow_right₀ C.one_le_k (by decide)

end Setup

namespace Setup

open Real ABC.Rational Probes

variable (C:Setup)

lemma power {j:ℕ} (hj:j≤10000):(C.k:ℝ)^j≤C.X :=
  (pow_le_pow_right₀ C.one_le_k hj).trans C.k_pow_le

lemma X_big:101≤C.X :=
  ((by norm_num:(101:ℝ)≤10^10).trans C.s_lo).trans
    (C.s_le_k.trans C.k_le_X)

lemma sq_le:C.k^2≤C.T := by
  have h:C.X≤C.T :=
    ((C.X_le_H.trans (le_self_pow₀ C.one_le_H (by decide:3 ≠ 0))).trans C.q_lo).trans C.T_lo
  exact_mod_cast (C.power (by decide:2≤10000)).trans h

lemma len_le:C.s^6+2≤C.T := by
  refine le_trans ?_ C.sq_le
  have h:C.s^6≤C.k := by
    exact_mod_cast (pow_le_pow_right₀ C.one_le_s (by decide:6≤300)).trans C.s_pow
  have k2:2≤C.k := by
    exact_mod_cast ((by norm_num:(2:ℝ)≤10^10).trans C.s_lo).trans C.s_le_k
  exact (add_le_add h k2).trans (by rw [← two_mul,sq]; exact Nat.mul_le_mul_right _ k2)

lemma log_dim {n:ℕ} (hn:0<n)
    (h:n≤C.T^(C.k^5)):log n≤C.X^5 := by
  have est:log C.T≤C.X^2 := by
    refine (log_le_log C.T_pos C.T_hi).trans ?_
    rw [log_pow,Nat.cast_ofNat,sq]
    exact mul_le_mul_of_nonneg (by linarith only [C.X_big]) C.log_H (by norm_num) C.X_pos.le
  refine (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow,log_pow,Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_right₀ C.one_le_X (by decide:3≤5))
  rw [pow_succ' C.X 2]
  exact mul_le_mul_of_nonneg (C.power (by decide)) est (by positivity) (sq_nonneg _)

lemma modulus_bound (ℓ:C.primes) :
    ((ℓ.val^C.s:ℕ):ℝ)≤exp (C.X^4-1) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (C.prime_hi ℓ) _).trans ?_
  apply (log_le_iff_le_exp (pow_pos (pow_pos C.H_pos _) _)).mp
  rw [log_pow,log_pow,Nat.cast_ofNat]
  have step := mul_le_mul_of_nonneg
    ((by norm_num:(100:ℝ)≤101).trans C.X_big) C.log_H (by norm_num) C.X_pos.le
  have x2:2≤C.X := by linarith only [C.X_big]
  calc
    _≤C.X*(C.X*C.X) :=
      mul_le_mul_of_nonneg (C.s_le_k.trans C.k_le_X) step (Nat.cast_nonneg _)
        (mul_nonneg C.X_pos.le C.X_pos.le)
    _≤_ := by
      rw [pow_succ C.X 3]
      linarith only [one_le_pow₀ (n := 3) C.one_le_X,
        mul_le_mul_of_nonneg_left x2 (pow_nonneg C.X_pos.le 3)]

lemma labels (r:Record C.param C.t) :
    ∃ z:C.Label→C.param.Axis→ℤ,z none=r.z ∧
      (∀ i,IsLabel (digitForm r.c) (z i)) ∧
      (∀ ℓ:C.primes,∀ j,(z (some ℓ) j:ZMod (ℓ.val^C.s))=z none j) ∧
      ∀ ℓ:C.primes,∀ j,|(z (some ℓ) j:ℝ)|≤exp (C.X^5) := by
  have hm (ℓ:C.primes):1<ℓ.val^C.s :=
    one_lt_pow₀ (C.prime ℓ).one_lt (NeZero.ne _)
  choose y label cong cost using fun ℓ:C.primes =>
    replace_label r (hm ℓ) (one_le_pow₀ C.one_le_X) (C.modulus_bound ℓ)
  refine ⟨fun i => i.elim r.z y,rfl,?_,cong,?_⟩
  · rintro (_ | ℓ)
    · exact target_label r
    · exact label ℓ
  · intro ℓ j
    refine (cost ℓ j).trans (exp_le_exp.mpr ?_)
    rw [pow_succ' C.X 4]
    exact mul_le_mul_of_nonneg_right (C.power (by decide)) (pow_nonneg C.X_pos.le _)

lemma cheap_probe (c:C.param.Code) (y:C.param.Axis→ℤ)
    (hy:∀ j,|(y j:ℝ)|≤exp (C.X^5))
    (i:Fin 3) (r j) :
    |((digitForm c).S β C.T (C.w.J C.T) y i r j:ℝ)| ≤
      exp (3*(C.T*C.X^995)) := by
  have hx:0≤C.X^5 := pow_nonneg C.X_pos.le _
  refine (abs_S_le (digitForm c) βpos.le (NeZero.pos _) hx
    (fun b => (hy b).trans (le_add_of_nonneg_right zero_le_one)) i
    (norm_g c i) r j).trans (exp_le_exp.mpr ?_)
  have tiny:3≤C.X^5 :=
    (by linarith only [C.X_big]:3≤C.X).trans (le_self_pow₀ C.one_le_X (by decide))
  have hμ:(digitForm c).mu β i+2≤C.X := by
    have hu:(digitForm c).K+(3:ℝ)≤C.X := by
      refine le_trans ?_ (C.power (by decide:2≤10000))
      exact_mod_cast K_rough c
    exact (add_le_add (mu_le (digitForm c) βhalf i)
      (by norm_num:(2:ℝ)≤3)).trans hu
  rw [mul_comm (C.T:ℝ),← mul_assoc 3]
  apply mul_le_mul_of_nonneg_right _ C.T_pos.le
  calc
    _≤(3*C.X^5)*C.X :=
      mul_le_mul_of_nonneg (by linarith only [tiny]) hμ (by positivity) C.X_pos.le
    _≤_ := by
      rw [mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ C.one_le_X (by decide))
        (by norm_num)

end Setup

open ABC ABC.Rational ABC.Witt ABC.Count ABC.Rational.Representatives Filter MvPolynomial

lemma shortCertificates (line:Line.ShortLine) (P:Param) (w:Length P)
    {σ ι:Type} [Fintype σ] [DecidableEq σ] [Finite ι]
    (F:Form σ P.E) (z:ι→σ→ℤ) (hz:∀ i,IsLabel F (z i))
    (T:ℕ) (hT:w.s^6+2≤T) (haxis:Fintype.card σ≤T) :
    ∀ᶠ p:ℕ in atTop,∀ [Fact p.Prime] (target:ι),
      HasCert
        (fun i j => (z i j:W p w.s (ZMod p)))
        (fun i ℓ => (F.S β T (w.J T) (z i) ℓ).map Int.cast)
        0 target ((w.s:ℝ)^2*(T*(p:ℝ)^(w.s-1)))
        (w.rho*(T*(p:ℝ)^(w.s-1))) := by
  have hs:3≤w.s := by
    exact_mod_cast ((by norm_num:(3:ℝ)≤10^10).trans w.s_lower)
  let:NeZero w.s := ⟨by omega⟩
  have hn := line βpos βle ⟨by unfold β; norm_num,w.s_lower⟩ (by omega) hT
  let v i ℓ := eval (z i) (F.a ℓ)
  have hu:∀ᶠ p:ℕ in atTop,∀ i ℓ,(v i ℓ:ZMod p) ≠ 0 :=
    eventually_all.mpr fun i =>
      eventually_all.mpr fun ℓ => oai[Effective.Rational.Certificates,Effective.Rational.eventual_nonzero] ((hz i).2 ℓ)
  filter_upwards [eventually_gt_atTop P.E,hn,hu] with p hp haux hne
  intro inst i
  obtain ⟨f,hf,hhit⟩ := haux fromDir fromDir_rightInverse
    (v i 0:W p w.s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (oai[Effective.Rational.Certificates,Effective.Rational.direction_ne] (v i) (hz i).1 (hne i))

  have hres:HasResidual p w.s F β w.rho T z i := by
    refine ⟨common F f,?_,fun ℓ => ?_⟩
    · rwa [common_eval]
    · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
      exact ⟨rep F β w.rho T f ℓ,deg_rep F ℓ hd (hf.2 ℓ).1,
        energy_rep F ℓ hd,fun j => jetExact Vanishing.stability F hp
          (w.rho_small.trans (by rw [w.tiny]; unfold β; norm_num)) hf ℓ _
          (oai[Rational.Residual,Rational.low_inc] F ℓ _ (hz j).1)⟩
  exact splitLemma hres hs w.rho_pos.le (w.rho_le.trans (by linarith only [P.ele])) haxis

lemma build (line:Line.ShortLine) (C:Setup) :
    Nonempty (Example C.toParams ℚ) := by
  obtain ⟨R⟩ := exists_record C.param C.t
  let F := digitForm R.c
  obtain ⟨z,target,label,cong,cheap⟩ := C.labels R
  let M (i:C.Label) := F.S β C.T (C.w.J C.T) (z i)
  have good:GoodProbe (C.σ.zeta*C.height none) (C.height none) (M none) := by
    have h:C.height none=C.T*C.t.H := by rw [← C.H_target]; rfl
    unfold M
    rw [h,target]
    exact R.goodThird C.w C.deficit C.bad C.sq_le
  have fits := Probes.shortFits C.w R.c C.sq_le
  refine oai[Effective.Rational.Deduction,Effective.Rational.from_integers] C.toParams z M ?_
    (C.log_dim Fintype.card_pos fits.row)
    (C.log_dim Fintype.card_pos fits.col) ?_ ?_
    cheap cong (fun ℓ => probe_mod F (cong ℓ) β C.T (C.w.J C.T))
    ?_ ?_ good.2.1
    (shortCertificates line C.param C.w F z label C.T C.len_le
      ((axis_le C.param).trans C.sq_le))
  · refine (axis_le C.param).trans ?_
    change C.k^2≤C.k^3
    exact pow_le_pow_right₀ (NeZero.pos C.k) (by decide)
  · refine fits.aspect.trans (add_le_add ?_ le_rfl)
    change (C.k:ℝ)^5≤(C.k^6:ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ C.one_le_k (by decide)
  · intro j
    rw [target,C.H_target]
    exact R.smallHeight C.bad j
  · intro i l h r c c'
    unfold M
    rw [Form.S_apply,Form.S_apply]
    split
    · next hr => rw [ite_eq_right (hr.symm ▸ Ne.symm h),mul_zero]
    · rw [zero_mul]
  · rintro (_ | ℓ)
    · exact good.1
    · exact C.cheap_probe _ _ (cheap ℓ)

theorem conclusion:Hillclimb.IsUpperBound (Hillclimb.tower 4 9980) := by
  apply reduce_triples
  intro t hc low
  obtain ⟨P,hP⟩ := prepare 9980 (by decide +kernel) t hc
  let C:Setup :=
    { toParams := P
      t := t
      H_target := hP
      deficit := low }
  obtain ⟨data⟩ := build Line.shortLine C
  exact one_target _ _ data

end OAI.NumberTheory.ABC.Effective.Rational

theorem hillclimb_upper:Hillclimb.IsUpperBound (Hillclimb.tower 4 9980) :=
  OAI.NumberTheory.ABC.Effective.Rational.conclusion
