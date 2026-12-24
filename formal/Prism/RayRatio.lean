import Prism.BulkAngles
open Real Finset

/-! The weighted norm ratio and the two-sided sum. -/
namespace Prism
noncomputable section

variable {k n i : ℕ} {u v : ℝ}

lemma gap_blocks (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hv : 0 < v) (he : inBulk k n v) (hi : i ∈ Ico 1 (k-1)) :
    (rayDen (foldRay k i) * exp (rayLog k (foldRay k i)))^2 ≤ (1+rayGain k i v)^n :=
  have h1 : (1:ℝ) ≤ foldRay k i := by exact_mod_cast (fold_info hi).1
  have h2 : (foldRay k i:ℝ) ≤ k := by
    exact_mod_cast (show foldRay k i ≤ k by have := (fold_info hi).2; omega)
  have h3 : (1:ℝ) ≤ k := h1.trans h2
  have h4 : (k:ℝ) ≤ n := Nat.cast_le.mpr hkn
  if ha : foldRay k i < 10 then
    weighted_sharp hn h1 h3 h4 h2 (short_gap hk hn hv he hi ha)
  else
    weighted_coarse hn (by exact_mod_cast (le_of_not_gt ha)) h3 h4 h2
      (long_gap (by omega) hn hv he hi)

lemma ray_rel (hk : 0 < k) (hv : 0 < v) (hi : i < k) :
    ‖wave k v i‖^2 * (1 + rayGain k i v) = ‖pole v (π/k)‖^2 := by
  have hd := dist_axis hk hv
  have ht := (dist_axis hk hv).trans_le (ray_dist hv hk hi)
  rw [wave,pole_sq,pole_sq,rayGain]
  field_simp
  unfold distSq
  ring


def rayWeight (k i : ℕ) :=
  rayDen (foldRay k i) * exp (rayLog k (foldRay k i))

lemma weighted_unit_ray (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hv : 0 < v) (he : inBulk k n v) (hi : i ∈ Ico 1 (k-1)) :
    rayWeight k i * ‖wave k v i‖^n ≤ ‖pole v (π/k)‖^n :=
  have hi' : i < k := by have := mem_Ico.mp hi; omega
  have hg := gap_blocks hk hn hkn hv he hi
  have ht := mul_le_mul_of_nonneg_left hg (show 0 ≤ (‖wave k v i‖^2)^n by positivity)
  by
    rw [←mul_pow,ray_rel (by omega) hv hi',mul_comm, pow_right_comm, pow_right_comm _ 2 n,
      ←mul_pow] at ht
    exact le_of_sq_le_sq ht (by positivity)

theorem weighted_axis_ray (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hu : 0 < u) (he : inBulk k n (near u)) (hi : i ∈ Ico 1 (k-1)) :
    rayWeight k i * ‖wave k u i‖^n ≤ ‖pole u (π/k)‖^n :=
  have hh := weighted_unit_ray hk hn hkn (near_pos hu) he hi
  if h1 : u ≤ 1 then by rw [near_left hu h1] at hh; exact hh
  else by
    rw [near_right hu (le_of_not_ge h1),wave,pole_reflect hu,pole_reflect hu,
      mul_pow,mul_pow,mul_left_comm] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hu n)

end
end Prism
