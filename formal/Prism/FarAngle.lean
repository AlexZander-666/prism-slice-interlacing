import Prism.BandJoin
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma band_low (k : ℕ) : k < 10^5*(band k+1) := by unfold band;omega

lemma high_angle (hl : 0 < l) (hk : l ≤ k) (hi : i ∈ Ico (band k) (l-band k)) :
    1/10^5 ≤ ray l i ∧ ray l i ≤ 2*π-1/10^5 := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr : 0 < π/l := by positivity
  have hh : (l:ℝ) ≤ 10^5*((band k:ℝ)+1) := by exact_mod_cast (hk.trans (band_low k).le)
  have he : 1/10^5 ≤ (2*(band k:ℝ)+1)*(π/l) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by norm_num) hp]
    linarith only [hh,mul_le_mul_of_nonneg_left two_le_pi
      (show (0:ℝ) ≤ 2*band k+1 by positivity),Nat.cast_nonneg (α:=ℝ) (band k)]
  rw [mem_Ico] at hi
  have h1 : (band k:ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i:ℝ)+1+band k ≤ l := by exact_mod_cast (by omega : i+1+band k ≤ l)
  unfold ray
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right h1 hr.le]
  · linarith only [he,mul_le_mul_of_nonneg_right h2 hr.le,mul_div_cancel₀ π hp.ne',
      show l*(π/l:ℝ)=π by field_simp]

lemma far_dist {θ : ℝ} (hy : 0 ≤ y) (h1 : 1/10^5 ≤ θ) (h2 : θ ≤ 2*π-1/10^5) :
    1/10^12 ≤ distSq y θ := by
  have hh := turn_cos (by norm_num : (0:ℝ) ≤ 1/10^5) h1 h2
  have ht := sine_half (by norm_num : (0:ℝ) ≤ 1/10^5)
    (by linarith only [two_le_pi])
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  unfold distSq
  linarith only [mul_le_mul_of_nonneg_left hh hy,hs, Real.sin_sq_add_cos_sq (1/10^5),
    sq_nonneg (y-cos (1/10^5))]

lemma far_wave (hl : 0 < l) (hk : l ≤ k) (hy : 0 ≤ y)
    (hi : i ∈ Ico (band k) (l-band k)) : ‖wave l y i‖ ≤ 10^6 := by
  have hh := high_angle hl hk hi
  have ht := far_dist hy hh.1 hh.2
  apply le_of_sq_le_sq _ (by norm_num)
  rw [wave,pole_sq]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/10^12) ht).trans (by norm_num)


end
end Prism

