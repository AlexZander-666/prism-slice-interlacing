import Prism.Ready
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
open Finset
variable {m n h i j : ℕ} {F G : ℂ⟦X⟧} {t : ℂ} {M R : ℝ}

open Real

lemma Good.slack (g : Good F m M) : exp M ≤ ‖chunk F m 1‖*2^(m+1) := by
  have hp : 2*M ≤ (m:ℝ)/2 := by linarith only [g.M_nonneg,g.size]
  have he := (exp_le_exp.mpr hp).trans (exp_half_pow m)
  rw [two_mul,exp_add] at he
  have ht := mul_le_mul_of_nonneg_left g.lower (exp_pos M).le
  have hu := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2 * ‖chunk F m 1‖)
  rw [pow_succ]
  linarith only [ht,hu]

lemma Good.quotient (g : Good F m M) (G : ℂ⟦X⟧) :
    ‖chunk (F*G) m 1 / chunk F m 1‖ ≤ 2 * stock G m := by
  have ht := rect_error F G (le_refl m) (le_of_eq (norm_one (α:=ℂ)))
  have hs := mul_le_mul_of_nonneg_right (g.stock_le.trans g.slack) (stock_pos G m)
  have hd := (le_of_mul_le_mul_right
    ((ht.trans hs).trans_eq (by ring : ‖chunk F m 1‖ * 2^(m+1)*stock G m =
      ‖chunk F m 1‖*stock G m * 2^(m+1))) (by positivity))
  have hu := norm_sub_norm_le (chunk (F*G) m 1) (chunk F m 1 * chunk G m 1)
  rw [norm_mul] at hu
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr g.nonzero)]
  linarith only [hd,hu,mul_le_mul_of_nonneg_left
    (chunk_bound G m (by norm_num : ‖(1:ℂ)‖ ≤ 2)) (norm_nonneg (chunk F m 1))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {v : List ℕ} {c : ℕ} {f : E → ℂ} {a : ℕ → E} {p : ℝ}

def amp (f : E → ℂ) (a : ℕ → E) (v : List ℕ) (m : ℕ) :=
  chunk (zed f a v 0) m 1

theorem Profile.remove (b : Profile f a R p) (r : Rate v R p M m) (hf : f 0 = 0)
    (hc : c ∈ v) :
    ‖amp f a (v.erase c) m / amp f a v m - 1‖ ≤ 24*p := by
  have hu := b.good r hf
  have he : zed f a v 0 * (X^c * pick f a v 0 c) = zed f a (v.erase c) 0 - zed f a v 0 := by
    rw [pick, mul_left_comm, mul_left_comm (zed f a v 0),PowerSeries.mul_inv_cancel _
      (zed_unit f a r.positive _),mul_one]
    linear_combination zed_erase f a hc 0
  have hs := (hu.quotient (X^c * pick f a v 0 c)).trans
    (mul_le_mul_of_nonneg_left (b.picked r hc) (by norm_num))
  rw [he,chunk_sub,sub_div,div_self hu.nonzero] at hs
  exact hs.trans_eq (by ring)

end
end Prism

