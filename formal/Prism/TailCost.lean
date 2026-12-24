import Prism.Head
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

lemma rect_prod {A : Type*} [CommSemiring A] (f g : ℕ → A) (m n : ℕ) :
    ∑ p ∈ rect m n, f p.1 * g p.2 =
      (∑ i ∈ range (m+1), f i) * ∑ j ∈ range (n+1), g j := by
  rw [rect, sum_product, sum_mul_sum]

lemma rect_late (F G : ℂ⟦X⟧) (ht : ‖t‖ ≤ 1) (hi : n+1 ≤ i+j) :
    ‖coeff i F * t^i * (coeff j G * t^j)‖ * 2^(n+1) ≤
      ‖coeff i F‖ * 2^i * (‖coeff j G‖ * 2^j) := by
  have hl : ‖t‖^i * ‖t‖^j ≤ 1 := by
    rw [←pow_add]
    exact pow_le_one₀ (norm_nonneg _) ht
  have hm : (2:ℝ)^(n+1) ≤ 2^i*2^j := by rw [←pow_add];exact pow_le_pow_right₀ (by norm_num) hi
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hl hm (by positivity) zero_le_one)
    (mul_nonneg (norm_nonneg (coeff i F)) (norm_nonneg (coeff j G)))
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow]
  linarith only [hh]

lemma rect_error (F G : ℂ⟦X⟧) (hn : n ≤ m) (ht : ‖t‖ ≤ 1) :
    ‖chunk (F*G) n t - chunk F m t * chunk G n t‖ * 2^(n+1) ≤ stock F m * stock G n := by
  let v := fun p : ℕ × ℕ ↦ coeff p.1 F * t^p.1 * (coeff p.2 G * t^p.2)
  let w := fun p : ℕ × ℕ ↦ ‖coeff p.1 F‖ * 2^p.1 * (‖coeff p.2 G‖ * 2^p.2)
  let s := rect m n
  let a := fun p : ℕ × ℕ ↦ p.1+p.2 ∈ range (n+1)
  have he : chunk F m t * chunk G n t = ∑ p ∈ s, v p :=
    (rect_prod (fun i ↦ coeff i F*t^i) (fun j ↦ coeff j G*t^j) m n).symm
  have hw : stock F m * stock G n = ∑ p ∈ s, w p :=
    (rect_prod (fun i ↦ ‖coeff i F‖*2^i) (fun j ↦ ‖coeff j G‖*2^j) m n).symm
  rw [he,hw,chunk_mul F G t hn,←sum_filter_add_sum_filter_not s a v]
  change ‖(∑ p ∈ s with a p, v p) - ((∑ p ∈ s with a p, v p)+_)‖ * _ ≤ _
  rw [sub_add_cancel_left,norm_neg]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ 2^(n+1))).trans
  rw [sum_mul]
  refine (sum_le_sum (g:=w) fun p hp ↦ rect_late F G ht ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ ↦ by unfold w; positivity))
  exact Nat.le_of_not_lt (mt mem_range.mpr (mem_filter.mp hp).2)

end
end Prism

