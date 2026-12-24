import Prism.LabelTurn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

def JetDiff (F : E → ℂ⟦X⟧) (m : ℕ) (z : E) :=
  ∀ i ≤ m, DifferentiableAt ℂ (fun y ↦ coeff i (F y)) z

lemma JetDiff.mul (hF : JetDiff F m z) (hG : JetDiff G m z) :
    JetDiff (fun y ↦ F y * G y) m z := by
  intro i hi
  simp only [coeff_mul]
  apply DifferentiableAt.fun_sum
  intro p hp
  have hh := Finset.mem_antidiagonal.mp hp
  exact (hF p.1 (by omega)).mul (hG p.2 (by omega))

lemma JetDiff.turn (hF : JetDiff F m z) :
    JetDiff (fun y ↦ Prism.turn (F y)) m z := by
  intro i hi
  simp only [turn_coeff]
  exact (hF i hi).const_mul _

lemma JetDiff.inv (hF : JetDiff F m z) (hc : constantCoeff (F z) ≠ 0) :
    JetDiff (fun y ↦ (F y)⁻¹) m z := by
  have h0 : DifferentiableAt ℂ (fun y ↦ constantCoeff (F y)) z := by
    simpa only [coeff_zero_eq_constantCoeff] using hF 0 (Nat.zero_le _)
  have hu : DifferentiableAt ℂ (fun y ↦ (constantCoeff (F y))⁻¹) z := h0.inv hc
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    simp only [coeff_inv i]
    by_cases he : i = 0
    · simp only [he,if_true]; exact hu
    simp only [if_neg he]
    apply hu.neg.mul
    apply DifferentiableAt.fun_sum
    intro p hp
    have hh := Finset.mem_antidiagonal.mp hp
    by_cases ht : p.2 < i
    · simp only [if_pos ht]
      exact (hF p.1 (by omega)).mul (ih p.2 ht (by omega))
    · simp only [if_neg ht]
      exact differentiableAt_const _

lemma JetDiff.spin (hF : JetDiff F m z) (hc : constantCoeff (F z) ≠ 0) :
    JetDiff (fun y ↦ Prism.spin (F y)) m z :=
  hF.turn.mul (hF.inv hc)

lemma jet_zed (hf : ∀ y, ‖y‖ < R → DifferentiableAt ℂ f y)
    (ha : ∀ c, ‖a c‖ ≤ c) (v : List ℕ) (hz : ‖z‖+m < R) :
    JetDiff (zed f a v) m z := by
  induction v generalizing z m with
  | nil =>
    intro i _
    simp only [zed,coeff_C]
    split
    · exact (hf z (by linarith [Nat.cast_nonneg (α:=ℝ) m])).cexp
    · exact differentiableAt_const _
  | cons c v ih =>
    intro i hi
    simp only [zed,map_sub,coeff_X_pow_mul']
    apply (ih hz i hi).fun_sub
    by_cases ht : c ≤ i
    · simp only [if_pos ht]
      have hh : ‖z+a c‖+(i-c:ℕ) < R := by
        rw [Nat.cast_sub ht]
        linarith [Nat.cast_le (α:=ℝ) |>.mpr hi,norm_add_le z (a c),ha c]
      exact DifferentiableAt.comp (f := fun w ↦ w + a c)
        (g := fun w ↦ coeff (i-c) (zed f a v w)) z (ih hh _ le_rfl)
        (differentiableAt_id.add_const (a c))
    · simp only [if_neg ht]
      exact differentiableAt_const _

lemma spin_diff (hf : ∀ y, ‖y‖ < R → DifferentiableAt ℂ f y)
    (ha : ∀ c, ‖a c‖ ≤ c) (hv : ∀ d ∈ v, 0 < d) (hz : ‖z‖+h < R) :
    DifferentiableAt ℂ (fun y ↦ coeff h (spin (zed f a v y))) z :=
  ((jet_zed hf ha v hz).spin (zed_unit f a hv z)) h le_rfl

end
end Prism

