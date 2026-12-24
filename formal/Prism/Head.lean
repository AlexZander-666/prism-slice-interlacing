import Prism.StrongSpin
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

/-- Evaluate the first m+1 terms. -/
def chunk (F : ℂ⟦X⟧) (m : ℕ) (t : ℂ) := ∑ i ∈ range (m+1), coeff i F * t^i

def stock (F : ℂ⟦X⟧) (m : ℕ) := ∑ i ∈ range (m+1), ‖coeff i F‖ * 2^i

lemma stock_pos (F : ℂ⟦X⟧) (m : ℕ) : 0 ≤ stock F m :=
  sum_nonneg fun _ _ ↦ by positivity

lemma chunk_at_zero (F : ℂ⟦X⟧) (m : ℕ) : chunk F m 0 = constantCoeff F := by
  rw [chunk,sum_eq_single_of_mem 0 (by simp)]
  · rw [pow_zero,mul_one,coeff_zero_eq_constantCoeff]
  · intro i _ hi
    rw [zero_pow hi,mul_zero]

lemma chunk_at_one (F : ℂ⟦X⟧) (m : ℕ) :
    chunk F m 1 = ∑ i ∈ range (m+1), coeff i F := by simp [chunk]

lemma chunk_bound (F : ℂ⟦X⟧) (m : ℕ) (ht : ‖t‖ ≤ 2) :
    ‖chunk F m t‖ ≤ stock F m :=
  (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
    rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ht _) (norm_nonneg _))

lemma chunk_sub (F G : ℂ⟦X⟧) (m : ℕ) (t : ℂ) :
    chunk (F-G) m t = chunk F m t - chunk G m t := by
  simp only [chunk,map_sub,sub_mul,sum_sub_distrib]

def rect (m n : ℕ) := range (m+1) ×ˢ range (n+1)

lemma rect_diag (hn : n ≤ m) (hi : i ≤ n) :
    (rect m n).filter (fun p ↦ p.1+p.2=i) = antidiagonal i := by
  ext p
  rw [mem_filter,rect,mem_product,mem_range,mem_range,mem_antidiagonal]
  omega

lemma chunk_mul (F G : ℂ⟦X⟧) (t : ℂ) (hn : n ≤ m) :
    chunk (F*G) n t = ∑ p ∈ rect m n with p.1+p.2 ∈ range (n+1),
      (coeff p.1 F * t^p.1) * (coeff p.2 G * t^p.2) := by
  let v := fun p : ℕ × ℕ ↦ (coeff p.1 F * t^p.1) * (coeff p.2 G * t^p.2)
  rw [chunk,←sum_fiberwise_eq_sum_filter (rect m n) (range (n+1)) (fun p ↦ p.1+p.2) v]
  apply sum_congr rfl
  intro i hi
  rw [rect_diag hn (Nat.le_of_lt_succ (mem_range.mp hi)),coeff_mul,sum_mul]
  apply sum_congr rfl
  intro p hp
  unfold v
  rw [←mem_antidiagonal.mp hp,pow_add]
  ring

end
end Prism

