import Prism.CapInput
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma EndData.loss_cost (g : EndData inv x a k n T m) (hj : j ≤ s) :
    500 * log x * s ≤ ((n:ℝ)-1) * ((capLoss (flag inv) m s j : ℝ)/(T+n:ℝ)) := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast g.frame.large
  have h1 : quarter x*(a+x) ≤ 2*x*a := by
    linarith only [mul_le_mul_of_nonneg_right g.huge.quarter_le g.ap.le,
      mul_le_mul_of_nonneg_left g.high g.huge.pos.le]
  have h3 : (T:ℝ)+n = (k:ℝ)*(a+x) := by rw [g.size,g.frame.multiple];ring
  have h4 : 2000*log x * (a+x) ≤ x*a := by
    have h5 : 4000*log x ≤ quarter x := by
      linarith only [g.huge.quarter_log,g.huge.quarter_pos]
    linarith only [h1,mul_le_mul_of_nonneg_right h5 (add_nonneg g.ap.le g.huge.pos.le)]
  rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) T])]
  have he : 2000*log x * (T+n:ℝ) ≤ n*a := by
    rw [h3,g.frame.multiple]
    linarith only [mul_le_mul_of_nonneg_right h4 g.frame.positive.le]
  have hl := g.loss_low hj
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (capLoss (flag inv) m s j))]

lemma capProd_pay (hn : 0 < n) (hb : b ≤ T) :
    0 ≤ capProd n T b ∧ capProd n T b ≤ exp (-((n:ℝ)-1)*((b:ℝ)/(T+n:ℝ))) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : ∀ i ∈ range (n-1), 0 ≤ 1-(b:ℝ)/(T+↑(i+1:ℕ)) := by
    intro i _
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      ((Nat.cast_le.mpr hb).trans (le_add_of_nonneg_right (by positivity))))
  refine ⟨prod_nonneg hl,?_⟩
  have he : capProd n T b ≤ ∏ _i ∈ range (n-1), exp (-((b:ℝ)/(T+n:ℝ))) := by
    apply prod_le_prod hl
    intro i hi
    have ht : (↑(i+1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (by rw [mem_range] at hi;omega)
    have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) b)
      (show 0 < (T:ℝ)+↑(i+1:ℕ) by positivity) (add_le_add_right ht (T:ℝ))
    linarith only [hu,add_one_le_exp (-((b:ℝ)/(T+n:ℝ)))]
  rw [prod_const,card_range,← Real.exp_nat_mul,Nat.cast_sub hn,Nat.cast_one,mul_neg] at he
  rw [neg_mul]
  exact he


end
end Prism

