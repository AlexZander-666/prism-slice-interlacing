import Prism.Choices
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A uniform secant inequality for the analytic factors. -/
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}

lemma one_sub_norm (z : ℂ) : 1-‖z‖ ≤ ‖1-z‖ := by
  simpa only [norm_one] using norm_sub_norm_le (1:ℂ) z

lemma one_sub_slit (hz : ‖z‖ < 1) : 1-z ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg];exact hz)

lemma log_move (ha : ‖a‖ ≤ 1/100) (hb : ‖b‖ ≤ 1/100) :
    ‖(Complex.log (1-b) - Complex.log (1-a)) + (b-a)‖ ≤ ‖b-a‖/50 := by
  let f := fun z : ℂ ↦ Complex.log (1-z) + z
  have hd : ∀ z ∈ closedBall (0:ℂ) (1/100), HasDerivAt f (-z/(1-z)) z := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hm := one_sub_slit (lt_of_le_of_lt hz (by norm_num))
    have hp := Complex.slitPlane_ne_zero hm
    have h1 := hasDerivAt_id' z
    convert! ((h1.const_sub 1).clog hm).fun_add h1 using 1
    change -z/(1-z) = -1/(1-z)+1
    field_simp
    ring
  have hu : ∀ z ∈ closedBall (0:ℂ) (1/100), ‖-z/(1-z)‖ ≤ 1/50 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hh := one_sub_norm z
    rw [norm_div,norm_neg,div_le_iff₀ (by linarith only [hh,hz])]
    linarith only [hh,hz]
  have he := (convex_closedBall (0:ℂ) (1/100)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hd z hz).hasDerivWithinAt) hu
    (show a ∈ closedBall 0 (1/100) by simpa only [mem_closedBall,dist_zero_right])
    (show b ∈ closedBall 0 (1/100) by simpa only [mem_closedBall,dist_zero_right])
  rw [show Complex.log (1-b)-Complex.log (1-a)+(b-a)=f b-f a by unfold f;ring,
    div_eq_inv_mul]
  simpa only [one_div] using he

lemma log_drop (ha : ‖a‖ ≤ 1/100) (hb : ‖b‖ ≤ 1/100)
    (hx : 0 ≤ x) (hs : ‖b-a-x‖ ≤ x/10) :
    (Complex.log (1-b)-Complex.log (1-a)).re ≤ -(x/2) ∧
    ‖Complex.log (1-b)-Complex.log (1-a)‖ ≤ 2*x := by
  have he := log_move ha hb
  have h1 := norm_sub_norm_le (b-a) (x:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at h1
  have h2 := (Complex.abs_re_le_norm _).trans hs
  rw [Complex.sub_re,Complex.ofReal_re] at h2
  have h3 := (Complex.re_le_norm _).trans he
  rw [Complex.add_re] at h3
  have ht := norm_sub_norm_le (Complex.log (1-b)-Complex.log (1-a)) (-(b-a))
  rw [norm_neg,sub_neg_eq_add] at ht
  exact ⟨by linarith only [hs,h1,h3,(abs_le.mp h2).1,hx],
    by linarith only [ht,he,hs,h1,hx]⟩

end
end Prism

