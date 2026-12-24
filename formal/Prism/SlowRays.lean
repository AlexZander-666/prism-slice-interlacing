import Prism.CoreFee
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}

def oddR (p : ℕ) : ℝ := 2*p+1

lemma oddR_pos (p : ℕ) : 1 ≤ oddR p :=
  le_add_of_nonneg_left (by positivity)

lemma oddR_log (p : ℕ) : rayLog (oddR p) p = oddR p / 10^6 := by
  have h := zero_lt_one.trans_le (oddR_pos p)
  rw [rayLog,show 2*(p:ℝ)+1 = oddR p from rfl]
  field_simp
  norm_num

lemma gap_odd (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hy : 0 < y) (he : inBulk k n y) (hi : i ∈ Ico 1 (k-1)) :
    (rayDen (foldRay k i) * allowance (oddR (foldRay k i)))^2 ≤ (1+rayGain k i y)^n := by
  have h1 : (1:ℝ) ≤ foldRay k i := by exact_mod_cast (fold_info hi).1
  have h2 : oddR (foldRay k i) ≤ n := by
    unfold oddR;exact_mod_cast (fold_info hi).2.trans hkn
  have h3 : (foldRay k i:ℝ) ≤ oddR (foldRay k i) := by unfold oddR;linarith only [h1]
  rw [allowance,←oddR_log]
  by_cases ht : foldRay k i < 10
  · exact weighted_sharp hn h1 (oddR_pos _) h2 h3 (short_gap hk hn hy he hi ht)
  · exact weighted_coarse hn (by exact_mod_cast (le_of_not_gt ht)) (oddR_pos _) h2 h3
      (long_gap (by omega) hn hy he hi)

lemma weighted_odd_raw (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hy : 0 < y) (he : inBulk k n y) (hi : i ∈ Ico 1 (k-1)) :
    rayDen (foldRay k i) * allowance (oddR (foldRay k i)) * ‖wave k y i‖^n ≤
      ‖pole y (π/k)‖^n := by
  have hi' : i < k := by have := mem_Ico.mp hi; omega
  have ht := mul_le_mul_of_nonneg_left (gap_odd hk hn hkn hy he hi)
    (show 0 ≤ (‖wave k y i‖^2)^n by positivity)
  rw [←mul_pow,ray_rel (by omega) hy hi',mul_comm,pow_right_comm,pow_right_comm _ 2 n,
    ←mul_pow] at ht
  exact le_of_sq_le_sq ht (by positivity)

lemma weighted_odd_abs (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hu : 0 < u) (he : inBulk k n (near u)) (hi : i ∈ Ico 1 (k-1)) :
    rayDen (foldRay k i) * allowance (oddR (foldRay k i)) * ‖wave k u i‖^n ≤
      ‖pole u (π/k)‖^n := by
  have hh := weighted_odd_raw hk hn hkn (near_pos hu) he hi
  by_cases h1 : u ≤ 1
  · rw [near_left hu h1] at hh;exact hh
  rw [near_right hu (le_of_not_ge h1),wave,pole_reflect hu,pole_reflect hu,
    mul_pow,mul_pow,mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (pow_pos hu n)


end
end Prism

