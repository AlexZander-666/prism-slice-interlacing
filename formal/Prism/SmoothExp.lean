import Prism.LinearGap
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

def soft (b : ℂ) := dslope Complex.exp 0 (-b)
def softLog (b : ℂ) := Complex.log (soft b)

lemma soft_zero : soft 0 = 1 := by
  rw [soft,neg_zero, dslope_same, Complex.deriv_exp, Complex.exp_zero]

lemma soft_eq (hb : b ≠ 0) : soft b = (1-Complex.exp (-b))/b := by
  rw [soft,dslope_of_ne _ (neg_ne_zero.mpr hb),slope_def_field,Complex.exp_zero,sub_zero,
    div_neg,←neg_div,neg_sub]

lemma soft_analytic : Differentiable ℂ soft :=
  have h : DifferentiableOn ℂ (dslope Complex.exp 0) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr Complex.differentiable_exp.differentiableOn
  (differentiableOn_univ.mp h).comp (differentiable_id.neg)

lemma soft_near (hb : ‖b‖ ≤ 1) : ‖soft b-1‖ ≤ ‖b‖ := by
  by_cases hz : b = 0
  · simp [hz,soft_zero]
  have hh := Complex.norm_exp_sub_one_sub_id_le (x:=-b) (by rwa [norm_neg])
  rw [norm_neg] at hh
  rw [soft_eq hz,div_sub_one hz,norm_div,div_le_iff₀ (norm_pos_iff.mpr hz),
    show 1-Complex.exp (-b)-b = -(Complex.exp (-b)-1- -b) by ring,norm_neg,←sq]
  exact hh

lemma soft_slit (hb : ‖b‖ ≤ 1/10) : soft b ∈ Complex.slitPlane := by
  have he := soft_near (le_trans hb (by norm_num))
  have hi := Complex.mem_slitPlane_of_norm_lt_one
    (show ‖soft b-1‖ < 1 by linarith only [he,hb])
  simpa only [add_sub_cancel] using hi

lemma softLog_analytic (hb : ‖b‖ ≤ 1/10) : DifferentiableAt ℂ softLog b :=
  (soft_analytic b).clog (soft_slit hb)

lemma softLog_exp (hb : ‖b‖ ≤ 1/10) : Complex.exp (softLog b) = soft b :=
  Complex.exp_log (Complex.slitPlane_ne_zero (soft_slit hb))

lemma softLog_tiny (hb : ‖b‖ ≤ 2*(1/100)) : ‖softLog b‖ ≤ 1/10 := by
  have he := soft_near (le_trans hb (by norm_num))
  have hh := Complex.norm_log_one_add_half_le_self (z:=soft b-1) (by linarith only [hb,he])
  rw [add_sub_cancel] at hh
  unfold softLog
  linarith only [hh,he,hb]


end
end Prism

