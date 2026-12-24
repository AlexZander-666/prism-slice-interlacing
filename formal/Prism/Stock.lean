import Prism.TailCost
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

lemma stock_constant (t : ℂ) (m : ℕ) : stock (C t) m = ‖t‖ := by
  rw [stock,sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [coeff_C,if_neg hi,norm_zero,zero_mul]

lemma stock_sub (F G : ℂ⟦X⟧) (m : ℕ) : stock (F-G) m ≤ stock F m + stock G m := by
  unfold stock
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [map_sub, ←add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

lemma stock_absent (F : ℂ⟦X⟧) (hh : m < h) : stock (X^h * F) m = 0 := by
  apply sum_eq_zero
  intro i hi
  simp only [mem_range] at hi
  rw [coeff_X_pow_mul',if_neg (by omega),norm_zero,zero_mul]

lemma stock_shift (F : ℂ⟦X⟧) (hh : h ≤ m) :
    stock (X^h * F) m = 2^h * stock F (m-h) := by
  unfold stock
  rw [show m+1=h+(m-h+1) by omega,sum_range_add,mul_sum]
  have hz : ∑ i ∈ range h, ‖coeff i (X^h*F)‖*2^i=0 :=
    sum_eq_zero fun i hi ↦ by rw [coeff_X_pow_mul',if_neg (not_le.mpr (mem_range.mp hi)),norm_zero,zero_mul]
  rw [hz,zero_add]
  exact sum_congr rfl fun i _ ↦ by
    rw [add_comm h,coeff_X_pow_mul,pow_add]
    ring

lemma geom_two_thirds (n : ℕ) : ∑ i ∈ range n, (2/3:ℝ)^i ≤ 3 := by
  linarith only [geom_sum_mul_neg (2/3:ℝ) n, pow_nonneg (by norm_num : (0:ℝ)≤2/3) n]

lemma stock_three (hm : ∀ i ≤ m, ‖coeff i F‖*3^i ≤ M) :
    stock F m ≤ 3*M :=
  have hM : 0 ≤ M := (mul_nonneg (norm_nonneg _) (by positivity)).trans (hm 0 (by omega))
  calc
    _ ≤ ∑ i ∈ range (m+1), (2/3:ℝ)^i*M := sum_le_sum fun i hi ↦ by
      have hh := mul_le_mul_of_nonneg_left (hm i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (by positivity : (0:ℝ) ≤ (2/3)^i)
      rw [mul_left_comm, ←mul_pow, show (2/3:ℝ)*3=2 by norm_num] at hh
      exact hh
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (geom_two_thirds _) hM

lemma stock_drift (hm : ∀ i ≤ m, ‖coeff i (drift F)‖*3^(i+1) ≤ M) :
    stock (drift F) m ≤ M :=
  (stock_three (M := M/3) fun i hi ↦ (le_div_iff₀ (by norm_num)).mpr (by
    rw [mul_assoc,←pow_succ]; exact hm i hi)).trans_eq (by ring)

end
end Prism

