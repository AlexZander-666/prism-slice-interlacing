import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Exponential

/-! Logarithmic derivatives for the signed label series. The formal variable
    records total selected capacity, including repeated labels. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section

variable {F G : ℂ⟦X⟧} {i h c : ℕ}

def turn (F : ℂ⟦X⟧) := X * d⁄dX ℂ F

def spin (F : ℂ⟦X⟧) := turn F * F⁻¹

lemma turn_coeff (F : ℂ⟦X⟧) : ∀ h : ℕ, coeff h (turn F) = h * coeff h F
  | 0 => by simp [turn, coeff_zero_eq_constantCoeff]
  | h+1 => by
    rw [turn,coeff_succ_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one,mul_comm]

lemma turn_sub (F G : ℂ⟦X⟧) : turn (F-G) = turn F-turn G := by
  rw [turn, map_sub, mul_sub]; rfl

lemma turn_mul (F G : ℂ⟦X⟧) : turn (F*G) = turn F*G + F*turn G := by
  unfold turn
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

lemma turn_Xpow (c : ℕ) : turn (X^c) = (c:ℂ⟦X⟧) * X^c := by
  cases c with
  | zero => simp [turn]
  | succ c =>
    rw [turn,derivative_pow,derivative_X,Nat.succ_sub_one,pow_succ]
    ring

lemma spin_zero (F : ℂ⟦X⟧) : coeff 0 (spin F) = 0 := by
  simp [spin,turn,coeff_zero_eq_constantCoeff]

lemma turn_from_spin (hF : constantCoeff F ≠ 0) : spin F * F = turn F := by
  rw [spin, mul_assoc, PowerSeries.inv_mul_cancel F hF,mul_one]

lemma turn_ratio (hF : constantCoeff F ≠ 0) (G : ℂ⟦X⟧) :
    turn (F*G⁻¹) = (F*G⁻¹) * (spin F-spin G) := by
  rw [turn_mul, ←turn_from_spin hF, mul_sub]
  rw [show turn G⁻¹ = -(G⁻¹ * spin G) by
    rw [turn, derivative_inv',spin,turn]
    ring]
  ring

lemma mul_X_coeff (c h : ℕ) (F : ℂ⟦X⟧) :
    coeff h ((c:ℂ⟦X⟧) * X^c * F) =
      if c ≤ h then c * coeff (h-c) F else 0 := by
  rw [mul_assoc, ←map_natCast (PowerSeries.C (R:=ℂ)) c, coeff_C_mul,coeff_X_pow_mul']
  split <;> simp

end
end Prism

