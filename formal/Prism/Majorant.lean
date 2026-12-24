import Prism.Curve
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section

open Finset
variable {m h c : ℕ} {u M L : ℝ} {F G : ℂ⟦X⟧}

def Major (F : ℂ⟦X⟧) (m : ℕ) (u M : ℝ) : Prop :=
  ∀ h ≤ m, ‖coeff h F‖ * u^h ≤ M * curve h

lemma Major.mono (h : Major F m u M) (hl : L ≥ M) :
    Major F m u L :=
  fun i hi ↦ (h i hi).trans (mul_le_mul_of_nonneg_right hl (curve_pos i).le)

lemma Major.cut (h : Major F m u M) (hl : c ≤ m) :
    Major F c u M := fun i hi ↦ h i (hi.trans hl)

lemma Major.add (hu : 0 ≤ u) (hF : Major F m u M) (hG : Major G m u L) :
    Major (F+G) m u (M+L) := by
  intro h hh
  rw [map_add,add_mul M]
  exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hu h)).trans
    (by rw [add_mul]; exact add_le_add (hF h hh) (hG h hh))

lemma Major.mul (hu : 0 ≤ u) (hF : Major F m u M) (hG : Major G m u L) :
    Major (F*G) m u (16*M*L) := by
  intro h hh
  have hM : 0 ≤ M := by
    exact (norm_nonneg (coeff 0 F)).trans (by simpa only [pow_zero,curve_zero,mul_one] using hF 0 (Nat.zero_le _))
  have hL : 0 ≤ L := by
    exact (norm_nonneg (coeff 0 G)).trans (by simpa only [pow_zero,curve_zero,mul_one] using hG 0 (Nat.zero_le _))
  rw [coeff_mul]
  calc
    _ ≤ (∑ p ∈ antidiagonal h, ‖coeff p.1 F * coeff p.2 G‖)*u^h :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hu _)
    _ ≤ ∑ p ∈ antidiagonal h, M*L*(curve p.1*curve p.2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      have he := mem_antidiagonal.mp hp
      rw [Complex.norm_mul,←he,pow_add,mul_mul_mul_comm, mul_mul_mul_comm M]
      exact mul_le_mul (hF _ (by omega)) (hG _ (by omega))
        (by positivity) (mul_nonneg hM (curve_pos _).le)
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (curve_conv h) (mul_nonneg hM hL)).trans_eq (by ring)

lemma Major.push (hu : 0 ≤ u) (hc : c ≤ h) (hF : Major F (h-c) u M) :
    ‖coeff h (X^c * F)‖ * u^h ≤ (4*u)^c * M * curve h := by
  have hM : 0 ≤ M := by
    exact (norm_nonneg (coeff 0 F)).trans (by simpa only [pow_zero,curve_zero,mul_one] using hF 0 (Nat.zero_le _))
  rw [coeff_X_pow_mul',if_pos hc]
  have he := curve_shift (h-c) c
  rw [Nat.sub_add_cancel hc] at he
  nth_rw 1 [show u^h = u^(h-c)*u^c by rw [←pow_add,Nat.sub_add_cancel hc]]
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((hF _ le_rfl).trans
    (mul_le_mul_of_nonneg_left he hM)) (pow_nonneg hu _)).trans_eq (by rw [mul_pow];ring)

end
end Prism

