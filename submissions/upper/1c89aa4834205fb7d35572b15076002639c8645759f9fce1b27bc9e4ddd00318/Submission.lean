import Hillclimb
import OAI.NumberTheory.ABC.Effective.Main

open OAI.NumberTheory.ABC.Effective

private theorem height_formula (eta : ℝ) (k m : Nat)
    (he : ⌈(64000 : ℝ) / eta⌉₊ = k) (hm : k * 50 = m) :
    heightThreshold eta = 2 ^ (2 ^ (3 * 2 ^ m)) := by
  unfold heightThreshold digitCount wittLength
  rw [he, ← pow_mul (2 : ℕ) k 50, hm, ← pow_mul (2 : ℕ) (2 ^ m) 3,
    mul_comm ((2 : ℕ) ^ m) 3]

private theorem double_height_le' (s : Nat) (H : Nat)
    (he : H = 2 ^ (2 ^ (3 * 2 ^ s))) :
    2 * H ≤ Hillclimb.tower 3 (s + 3) := by
  have hH : H ≤ Hillclimb.tower 3 (s + 2) := by
    simp only [Hillclimb.tower, he]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [pow_add, mul_comm 3]
    exact Nat.mul_le_mul_left _ (by decide)
  refine le_trans (Nat.mul_le_mul_left 2 hH) ?_
  simp only [Hillclimb.tower, ← pow_succ' 2]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hp : (2 : ℕ) ^ (s + 2) < 2 ^ (s + 3) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hp)

private theorem bound_of_height (s : Nat)
    (hh : 2 * heightThreshold (1 / 3) ≤ Hillclimb.tower 3 s) :
    Hillclimb.IsUpperBound (Hillclimb.tower 4 s) := by
  intro a b c ha hb hab hc hq
  by_contra! hlarge
  have hcpos : 0 < c := by omega
  have hpow : 2 ^ (2 * heightThreshold (1 / 3)) ≤ c :=
    le_trans (Nat.pow_le_pow_right (by decide) hh) hlarge.le
  have htwo : (0 : ℝ) < (2 : ℝ) ^ (2 * heightThreshold (1 / 3)) := by positivity
  have hpowR : (2 : ℝ) ^ (2 * heightThreshold (1 / 3)) ≤ (c : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log htwo hpowR
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have ht := Real.log_two_gt_d9
    linarith
  have hhh : (0 : ℝ) ≤ (heightThreshold (1 / 3) : ℝ) := by positivity
  have hheight : (heightThreshold (1 / 3) : ℝ) ≤ Real.log c := by
    nlinarith [mul_nonneg hhh (sub_nonneg.mpr hlog2.le)]
  have hr := log_radical_bound (1 / 3) (by norm_num) (by norm_num)
    a b c ha hb hab hc hheight
  let r := Hillclimb.radical (a * b * c)
  change (1 - 1 / 3) * Real.log c < Real.log r at hr
  have rpos : 0 < r := by
    unfold r Hillclimb.radical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqr : (r : ℝ) ^ 3 ≤ (c : ℝ) ^ 2 := by exact_mod_cast hq
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (r : ℝ) ^ 3) hqr
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hr hl
  linarith


theorem hillclimb_upper : Hillclimb.IsUpperBound (Hillclimb.tower 4 9600003) :=
  bound_of_height _ (double_height_le' 9600000 _
    (height_formula (1 / 3) 192000 9600000 (by norm_num) (by decide)))
