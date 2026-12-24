import Prism.Stock
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

/-- Formal integration of the logarithmic derivative up to degree m. -/
def primitive (F : ℂ⟦X⟧) (m : ℕ) (t : ℂ) :=
  ∑ i ∈ range m, coeff i (drift F) / (↑(i+1:ℕ) : ℂ) * t^(i+1)

lemma primitive_zero (F : ℂ⟦X⟧) (m : ℕ) : primitive F m 0 = 0 := by
  simp [primitive]

lemma primitive_cost (F : ℂ⟦X⟧) (m : ℕ) (ht : ‖t‖ ≤ 1) :
    ‖primitive F (m+1) t‖ ≤ stock (drift F) m := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,norm_div,norm_pow, Complex.norm_natCast,Nat.cast_add_one]
  exact mul_le_mul (div_le_self (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    ((pow_le_one₀ (norm_nonneg _) ht).trans (one_le_pow₀ (by norm_num))) (by positivity)
      (norm_nonneg _)

lemma primitive_deriv (F : ℂ⟦X⟧) (m : ℕ) (t : ℂ) :
    HasDerivAt (primitive F (m+1)) (chunk (drift F) m t) t := by
  unfold primitive chunk
  apply HasDerivAt.fun_sum
  intro i _
  have hp : (↑(i+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  convert! (hasDerivAt_pow (i+1) t).const_mul
      (coeff i (drift F) / (↑(i+1:ℕ) : ℂ)) using 1
  rw [Nat.succ_sub_one,←mul_assoc,div_mul_cancel₀ _ hp]

lemma chunk_deriv (F : ℂ⟦X⟧) (m : ℕ) (t : ℂ) :
    HasDerivAt (chunk F (m+1)) (chunk (d⁄dX ℂ F) m t) t := by
  have hd : HasDerivAt (fun t : ℂ ↦ ∑ i ∈ range (m+1), coeff (i+1) F * t^(i+1))
      (chunk (d⁄dX ℂ F) m t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    convert! (hasDerivAt_pow (i+1) t).const_mul (coeff (i+1) F) using 1
    rw [coeff_derivative,Nat.succ_sub_one,Nat.cast_add_one,mul_assoc]
  unfold chunk
  simp_rw [sum_range_succ' _ (m+1),pow_zero,mul_one]
  exact hd.add_const _

def residual (F : ℂ⟦X⟧) (m : ℕ) (t : ℂ) :=
  chunk F m t * Complex.exp (-primitive F m t)

lemma residual_deriv (hF : constantCoeff F = 1) (m : ℕ) (t : ℂ) :
    HasDerivAt (residual F (m+1))
      ((chunk (F * drift F) m t - chunk F (m+1) t * chunk (drift F) m t)
        * Complex.exp (-primitive F (m+1) t)) t := by
  have hz : constantCoeff F ≠ 0 := hF.symm ▸ one_ne_zero
  rw [drift_mul hz]
  convert! (chunk_deriv F m t).fun_mul (primitive_deriv F m t).fun_neg.cexp using 1
  ring

end
end Prism

