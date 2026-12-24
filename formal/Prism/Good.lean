import Prism.Residual
import Prism.ZStock
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

open Real

def fracTail (m : ℕ) : ℝ := exp (-((m:ℝ)/4))

structure Good (F : ℂ⟦X⟧) (m : ℕ) (M : ℝ) : Prop where
  base : constantCoeff F = 1
  big : 8 ≤ m
  size : 12*M ≤ m
  stock_le : stock F m ≤ exp M
  slope : stock (drift F) (m-1) ≤ M

lemma fracTail_pos (m : ℕ) : 0 < fracTail m := exp_pos _

lemma fracTail_small (h : 8 ≤ m) : fracTail m ≤ 1/2 := by
  have hm : (8:ℝ) ≤ m := by exact_mod_cast h
  rw [fracTail,exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hm,add_one_le_exp (m/4)])

lemma Good.M_nonneg (g : Good F m M) : 0 ≤ M := (stock_pos _ _).trans g.slope

lemma Good.approx (g : Good F m M) : ‖residual F m 1 - 1‖ ≤ fracTail m := by
  have h0 := g.big
  cases m with
  | zero => omega
  | succ i => exact residual_error g.base g.stock_le g.slope g.size

lemma Good.prim (g : Good F m M) (ht : ‖t‖ ≤ 1) : ‖primitive F m t‖ ≤ M := by
  have h0 := g.big
  cases m with
  | zero => omega
  | succ i => exact (primitive_cost F i ht).trans g.slope

lemma Good.lower (g : Good F m M) : 1 ≤ 2*exp M * ‖chunk F m 1‖ := by
  have ht := g.prim (le_of_eq norm_one)
  have hh : ‖Complex.exp (-primitive F m 1)‖ ≤ exp M :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by rw [norm_neg];exact ht))
  have he := mul_le_mul_of_nonneg_left hh (norm_nonneg (chunk F m 1))
  have hx := norm_sub_norm_le (1:ℂ) (residual F m 1)
  rw [norm_one,norm_sub_rev] at hx
  have hy := hx.trans (g.approx.trans (fracTail_small g.big))
  rw [residual,norm_mul] at hy
  linarith only [he,hy]

lemma Good.nonzero (g : Good F m M) : chunk F m 1 ≠ 0 :=
  fun h ↦ by have := g.lower;rw [h,norm_zero,mul_zero] at this;norm_num at this

end
end Prism

