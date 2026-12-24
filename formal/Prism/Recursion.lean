import Prism.Majorant
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section

open Finset
variable {m h c : ℕ} {u M L : ℝ} {F G Q P : ℂ⟦X⟧}

lemma Major.nonneg (hF : Major F m u M) : 0 ≤ M := by
  have hx := hF 0 (Nat.zero_le m)
  rw [pow_zero,mul_one,curve_zero,mul_one] at hx
  exact (norm_nonneg _).trans hx

lemma major_turn (hu : 0 ≤ u) (h₀ : ‖coeff 0 F‖ ≤ M)
    (hG : coeff 0 G = 0) (he : turn F = F*G)
    (hh : ∀ i ≤ m, ‖coeff i G‖*u^i ≤ (i:ℝ)*(1/16)*curve i) :
    Major F m u M := by
  have hM := (norm_nonneg _).trans h₀
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hm
    by_cases hz : h=0
    · simpa only [hz,pow_zero,mul_one,curve_zero] using h₀
    have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
    let Y := F - monomial h (coeff h F)
    have hy : Major Y h u M := by
      intro i hi
      unfold Y
      rw [map_sub,coeff_monomial]
      split
      · subst i; rw [sub_self,norm_zero,zero_mul]; exact mul_nonneg hM (curve_pos _).le
      · rw [sub_zero]; exact ih i (by omega) (hi.trans hm)
    have hg : Major G h u ((h:ℝ)*(1/16)) := fun i hi ↦
      (hh i (hi.trans hm)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by norm_num)) (curve_pos _).le)
    have hc : coeff h (Y*G) = coeff h (F*G) := by
      rw [coeff_mul,coeff_mul]
      apply sum_congr rfl
      intro p hph
      have hx := mem_antidiagonal.mp hph
      unfold Y
      rw [map_sub,coeff_monomial]
      split
      · rw [show p.2 = 0 by omega,hG,mul_zero,mul_zero]
      · rw [sub_zero]
    have hx := hy.mul hu hg h le_rfl
    rw [hc,←he,turn_coeff,Complex.norm_mul,Complex.norm_natCast,mul_assoc] at hx
    exact (mul_le_mul_iff_of_pos_left hp).mp (hx.trans_eq (by ring))

lemma major_pick (hu : 0 ≤ u) (hc : 0 < c) (hQ : Major Q m u M)
    (he : P = Q + X^c*(Q*P)) (hs : (4*u)^c * 32 * M ≤ 1) :
    Major P m u (2*M) := by
  have hM := hQ.nonneg
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hm
    rw [he,map_add]
    by_cases hp : c ≤ h
    · have hP : Major P (h-c) u (2*M) :=
        fun i hi ↦ ih i (by omega) (by omega)
      have hv := ((hQ.cut (by omega)).mul hu hP).push hu hp
      have ht := mul_le_mul_of_nonneg_right hs (mul_nonneg hM (curve_pos h).le)
      apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hu _)).trans
      rw [add_mul]
      linarith only [hv,ht,hQ h hm]
    · rw [coeff_X_pow_mul',if_neg hp,add_zero]
      exact hQ.mono (by linarith only [hM] : 2*M ≥ M) h hm

end
end Prism

