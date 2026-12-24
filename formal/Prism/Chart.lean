import Prism.Removal
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

def chart (F : ℂ⟦X⟧) (m : ℕ) := primitive F m 1 + Complex.log (residual F m 1)

lemma near_one_log {z : ℂ} (h : ‖z-1‖ ≤ 1/2) :
    z ∈ Complex.slitPlane ∧ ‖Complex.log z‖ ≤ 2*‖z-1‖ := by
  have he := Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt h one_half_lt_one)
  have hs := Complex.norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at he hs
  exact ⟨he, hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩

lemma Good.residual_near (g : Good F m M) : ‖residual F m 1 - 1‖ ≤ 1/2 :=
  g.approx.trans (fracTail_small g.big)

lemma Good.exp_chart (g : Good F m M) : Complex.exp (chart F m) = chunk F m 1 := by
  have h := Complex.slitPlane_ne_zero (near_one_log g.residual_near).1
  rw [chart,Complex.exp_add,Complex.exp_log h,residual,mul_left_comm,←Complex.exp_add,
    add_neg_cancel,Complex.exp_zero,mul_one]

lemma Good.chart_bound (g : Good F m M) : ‖chart F m‖ ≤ M + 2 * fracTail m :=
  (norm_add_le _ _).trans (add_le_add (g.prim (le_of_eq norm_one))
    ((near_one_log g.residual_near).2.trans (mul_le_mul_of_nonneg_left g.approx (by norm_num))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z : E} {Y : E → ℂ⟦X⟧}

lemma JetDiff.chunk (h : JetDiff Y m z) (t : ℂ) :
    DifferentiableAt ℂ (fun y ↦ Prism.chunk (Y y) m t) z := by
  unfold Prism.chunk
  apply DifferentiableAt.fun_sum
  intro i hi
  exact (h i (Nat.le_of_lt_succ (mem_range.mp hi))).mul_const _

lemma JetDiff.primitive (h : JetDiff Y m z) (hc : constantCoeff (Y z) ≠ 0) :
    DifferentiableAt ℂ (fun y ↦ Prism.primitive (Y y) m 1) z := by
  simp only [Prism.primitive,drift_coeff,div_eq_mul_inv]
  apply DifferentiableAt.fun_sum
  intro i hi
  exact ((h.spin hc (i+1) (mem_range.mp hi)).mul_const _).mul_const _

lemma JetDiff.chart (h : JetDiff Y m z) (g : Good (Y z) m M) :
    DifferentiableAt ℂ (fun y ↦ Prism.chart (Y y) m) z :=
  have hu := h.primitive (by rw [g.base];exact one_ne_zero)
  hu.add (((h.chunk 1).mul hu.fun_neg.cexp).clog (near_one_log g.residual_near).1)

end
end Prism

