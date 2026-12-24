import Prism.CoreFactor
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

lemma zoomLog_step (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k) :
    ‖zoomLog k (z+1)-zoomLog k z - (↑(1/k:ℝ):ℂ)‖ ≤ 1/50 * (1/k:ℝ) := by
  have he := log_move (coreR_small hk hz) (coreR_small hk hz1)
  have hh : (z+1)/k-z/k = (↑(1/k:ℝ):ℂ) := by
    rw [←sub_div,add_sub_cancel_left,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at he
  rw [zoomLog,zoomLog,show -Complex.log (1-(z+1)/k) - -Complex.log (1-z/k) - (↑(1/k:ℝ):ℂ)
      = -(Complex.log (1-(z+1)/k) - Complex.log (1-z/k) + (↑(1/k:ℝ):ℂ)) by ring,norm_neg]
  exact he.trans_eq (by ring)

lemma coreJ_diff (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k)
    (hb : ‖b‖ ≤ 1/1000) :
    ‖coreJ k b (z+1)-coreJ k b z - (↑(1/k:ℝ):ℂ)‖ ≤ 1/10 * (1/k:ℝ) := by
  have hh := softLog_lip (zoom_soft hk hz hb) (zoom_soft hk hz1 hb)
  rw [←sub_mul,norm_mul] at hh
  have he := mul_le_mul (zoom_step hk hz hz1) hb (norm_nonneg _) (by positivity)
  rw [coreJ,coreJ,add_sub_add_comm,sub_sub_sub_cancel_right,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  linarith only [hh,he,zoomLog_step hk hz hz1,show 0 < (1/k:ℝ) by positivity,
    show (4/(k:ℝ))*(1/1000) = (4/1000)*(1/(k:ℝ)) by ring]

lemma coreJ_step (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k)
    (hb : ‖b‖ ≤ 1/1000) :
    9/10*(1/k:ℝ) ≤ (coreJ k b (z+1)-coreJ k b z).re ∧
    ‖coreJ k b (z+1)-coreJ k b z‖ ≤ 2*(1/k:ℝ) := by
  have hh := coreJ_diff hk hz hz1 hb
  have h1 := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.ofReal_re] at h1
  have h2 := norm_sub_norm_le (coreJ k b (z+1)-coreJ k b z) (↑(1/k:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h2
  exact ⟨by linarith only [(abs_le.mp h1).1],
    by linarith only [h2,hh,show 0 < (1/k:ℝ) by positivity]⟩


end
end Prism

