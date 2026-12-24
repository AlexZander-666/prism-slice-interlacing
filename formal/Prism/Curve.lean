import Prism.EulerSeries
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section

open Finset
variable {h i j c m : ℕ} {u M L : ℝ} {F G : ℂ⟦X⟧}

def curve (h : ℕ) : ℝ := 1/((h:ℝ)+1)^2

lemma curve_pos (h : ℕ) : 0 < curve h := by unfold curve; positivity
lemma curve_zero : curve 0 = 1 := by norm_num [curve]
lemma curve_le (h : ℕ) : curve h ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (show 1 ≤ ((h:ℝ)+1)^2 by
    nlinarith [Nat.cast_nonneg (α:=ℝ) h]) |>.trans (by norm_num)

lemma curve_sum (m : ℕ) : ∑ i ∈ range m, curve i ≤ 2 :=
  let f := fun n : ℕ ↦ (2:ℝ)/(n+1)
  have hh : ∀ i, curve i ≤ f i - f (i+1) := fun i ↦ by
    unfold f curve
    rw [Nat.cast_add_one]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  (sum_le_sum (s := range m) (fun i _ ↦ hh i)).trans (by
    rw [sum_range_sub']
    exact (sub_le_self _ (by unfold f; positivity)).trans (by norm_num [f]))

lemma curve_grow (h : i ≤ j) : curve j ≤ 4 * curve (i+j) := by
  rw [curve, curve, Nat.cast_add]
  have h₁ : (i:ℝ) ≤ j := Nat.cast_le.mpr h
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+j+1)
    (by linarith : (i:ℝ)+j+1 ≤ 2*(j+1)) 2
  field_simp
  linarith only [h₂]

lemma curve_prod (i j : ℕ) : curve i * curve j ≤ (curve i + curve j)*(4*curve (i+j)) :=
  if h : i ≤ j then mul_le_mul (le_add_of_nonneg_right (curve_pos _).le)
    (curve_grow h) (curve_pos _).le (add_nonneg (curve_pos _).le (curve_pos _).le)
  else by
    have he := curve_grow (le_of_not_ge h)
    rw [add_comm j i] at he
    rw [mul_comm (curve i)]
    exact mul_le_mul (le_add_of_nonneg_left (curve_pos _).le) he (curve_pos _).le
      (add_nonneg (curve_pos _).le (curve_pos _).le)

lemma curve_conv (h : ℕ) : ∑ p ∈ antidiagonal h, curve p.1 * curve p.2 ≤ 16*curve h :=
  have hx : ∑ p ∈ antidiagonal h, curve p.1 ≤ 2 := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ curve i)]
    exact curve_sum _
  have hy : ∑ p ∈ antidiagonal h, curve p.2 ≤ 2 := by
    exact (Nat.sum_antidiagonal_swap (n:=h) (f := fun p ↦ curve p.1)).le.trans hx
  calc
    _ ≤ ∑ p ∈ antidiagonal h, (curve p.1 + curve p.2)*(4*curve h) :=
      sum_le_sum fun p hp ↦ by simpa only [mem_antidiagonal.mp hp] using curve_prod p.1 p.2
    _ ≤ _ := by
      rw [←sum_mul,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_right (add_le_add hx hy)
        (mul_nonneg (by norm_num) (curve_pos h).le)).trans_eq (by ring)

lemma curve_shift (i c : ℕ) : curve i ≤ (4:ℝ)^c * curve (i+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h₁ : curve (i+c) ≤ 4 * curve (i+c+1) := by
      simp only [curve,Nat.cast_add_one]
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) (i+c)]
    rw [pow_succ, ←add_assoc, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end
end Prism

