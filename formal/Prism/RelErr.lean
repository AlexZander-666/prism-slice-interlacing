import Prism.Family
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section


variable {z y w : ℂ} {p q : ℝ}

/-- Relative errors with nonzero denominator. -/
structure RelErr (z w : ℂ) (p : ℝ) : Prop where
  base : w ≠ 0
  bound : ‖z/w-1‖ ≤ p

lemma RelErr.mono (h : RelErr z w p) (hp : p ≤ q) : RelErr z w q :=
  ⟨h.base,h.bound.trans hp⟩

lemma RelErr.nn (h : RelErr z w p) : 0 ≤ p := (norm_nonneg _).trans h.bound

lemma RelErr.diff (h : RelErr z w p) : ‖z-w‖ ≤ p * ‖w‖ := by
  have hu := h.bound
  rw [div_sub_one h.base,norm_div,div_le_iff₀ (norm_pos_iff.mpr h.base)] at hu
  exact hu

lemma RelErr.of_sub (hw : w ≠ 0) (h : ‖z-w‖ ≤ p*‖w‖) : RelErr z w p := by
  refine ⟨hw,?_⟩
  rw [div_sub_one hw,norm_div,div_le_iff₀ (norm_pos_iff.mpr hw)]
  exact h

lemma RelErr.above (h : RelErr z w p) (hp : p ≤ 1) : ‖z‖ ≤ 2*‖w‖ := by
  linarith only [h.diff, norm_sub_norm_le z w,mul_le_of_le_one_left (norm_nonneg w) hp]

lemma RelErr.below (h : RelErr z w p) (hp : p ≤ 1/2) : ‖w‖ ≤ 2*‖z‖ := by
  have ht := norm_sub_norm_le w z
  rw [norm_sub_rev] at ht
  linarith only [h.diff,ht,mul_le_mul_of_nonneg_right hp (norm_nonneg w)]

lemma RelErr.flip (h : RelErr z w p) (hp : p ≤ 1/2) : RelErr w z (2*p) := by
  have hu := h.below hp
  apply RelErr.of_sub
  · exact norm_pos_iff.mp (by linarith only [hu, norm_pos_iff.mpr h.base])
  · rw [norm_sub_rev]
    linarith only [h.diff,mul_le_mul_of_nonneg_left hu h.nn]

lemma RelErr.chain (hy : RelErr z y p) (hw : RelErr y w q) (hq : q ≤ 1) :
    RelErr z w (2*p+q) :=
  RelErr.of_sub hw.base (by
    have ht := mul_le_mul_of_nonneg_left (hw.above hq) hy.nn
    linarith only [ht,hy.diff,hw.diff,norm_sub_le_norm_sub_add_norm_sub z y w])

lemma RelErr.exponent (h : ‖z-w‖ ≤ p) (hp : p ≤ 1) :
    RelErr (Complex.exp z) (Complex.exp w) (2*p) :=
  ⟨Complex.exp_ne_zero _,by
    rw [←Complex.exp_sub]
    exact (Complex.norm_exp_sub_one_le (h.trans hp)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))⟩

end
end Prism

