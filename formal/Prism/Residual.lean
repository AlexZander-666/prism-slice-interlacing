import Prism.Primitive
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

open Real Metric

lemma exp_half_pow (m : ℕ) : exp ((m:ℝ)/2) ≤ 2^m :=
  have h1 : exp (1/2) ≤ 2 := le_of_sq_le_sq
    (by rw [sq, ←exp_add, show (1:ℝ)/2+1/2=1 by ring];linarith only [exp_one_lt_d9])
    (by norm_num)
  by rw [div_eq_mul_one_div,exp_nat_mul];exact pow_le_pow_left₀ (exp_pos _).le h1 _

lemma exp_small_fee (hm : 12*M ≤ (m:ℝ)) :
    exp (3*M) ≤ exp (-((m:ℝ)/4))*2^m :=
  (exp_le_exp.mpr (by linarith only [hm] : 3*M ≤ -((m:ℝ)/4)+m/2)).trans
    (by rw [exp_add];exact mul_le_mul_of_nonneg_left (exp_half_pow _) (exp_pos _).le)

lemma residual_slope (hF : constantCoeff F = 1)
    (hu : stock F (m+1) ≤ exp M) (hv : stock (drift F) m ≤ M)
    (hm : 12*M ≤ ↑(m+1:ℕ)) (ht : ‖t‖ ≤ 1) :
    ‖deriv (residual F (m+1)) t‖ ≤ exp (-(↑(m+1:ℕ)/4)) := by
  have hM := (stock_pos _ _).trans hv
  have he := mul_le_mul hu hv (stock_pos _ _) (exp_pos _).le
  have hr := (rect_error F (drift F) (Nat.le_succ m) ht).trans he
  have hg := primitive_cost F m ht
  have hc : ‖Complex.exp (-primitive F (m+1) t)‖ ≤ exp M := (Complex.norm_exp_le_exp_norm (-primitive F (m+1) t)).trans
    (exp_le_exp.mpr (by rw [norm_neg];exact hg.trans hv))
  rw [(residual_deriv hF m t).deriv, norm_mul]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^(m+1))
  rw [mul_right_comm]
  have hx := mul_le_mul hr hc (norm_nonneg _) (by positivity)
  have hy : exp M*M*exp M ≤ exp (3*M) := by
    rw [show 3*M=M+M+M by ring,exp_add,exp_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [add_one_le_exp M] : M ≤ exp M) (exp_pos _).le) (exp_pos _).le
  exact hx.trans (hy.trans (exp_small_fee hm))

theorem residual_error (hF : constantCoeff F = 1)
    (hu : stock F (m+1) ≤ exp M) (hv : stock (drift F) m ≤ M)
    (hm : 12*M ≤ ↑(m+1:ℕ)) :
    ‖residual F (m+1) 1 - 1‖ ≤ exp (-(↑(m+1:ℕ)/4)) :=
  have hh := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (residual_deriv hF m t).differentiableAt)
    (fun t ht ↦ residual_slope hF hu hv hm (by simpa only [mem_closedBall,dist_zero_right] using ht))
    (mem_closedBall_self zero_le_one) (show (1:ℂ) ∈ closedBall 0 1 by simp)
  have hz : residual F (m+1) 0 = 1 := by
    rw [residual,chunk_at_zero,hF,primitive_zero,neg_zero,Complex.exp_zero,mul_one]
  by simpa only [hz,sub_zero,norm_one,mul_one] using hh

end
end Prism

