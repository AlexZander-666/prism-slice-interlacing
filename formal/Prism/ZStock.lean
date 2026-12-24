import Prism.Stock
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {p M : ℝ}

lemma Profile.weight (b : Profile f a R p) (hz : ‖z‖+c < R) :
    ‖Complex.exp (f (z+a c))‖ ≤ p^c * ‖Complex.exp (f z)‖ := by
  induction c with
  | zero => simp [b.zero]
  | succ c ih =>
    rw [Nat.cast_add_one] at hz
    have hs : ‖z+a c‖+1 < R :=
      by linarith only [hz, norm_add_le z (a c), b.size c]
    have he := b.decay c (z+a c) hs
    rw [add_assoc, add_sub_cancel, Complex.exp_sub,norm_div] at he
    rw [pow_succ',mul_assoc]
    exact ((div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))).mp he).trans
      (mul_le_mul_of_nonneg_left (ih (by linarith only [hz])) b.fee.le)

lemma Profile.stock_zed (b : Profile f a R p) (hv : ∀ c ∈ v, 0 < c)
    (hz : ‖z‖+m < R) :
    stock (zed f a v z) m ≤ (1+2*p)^v.length * ‖Complex.exp (f z)‖ := by
  induction v generalizing m z with
  | nil => simp [zed,stock_constant]
  | cons c v ih =>
    have hp := b.fee
    have hc := hv c List.mem_cons_self
    have ht := fun i hi ↦ hv i (List.mem_cons_of_mem c hi)
    have hr := ih ht hz
    rw [zed,List.length_cons,pow_succ]
    apply (stock_sub _ _ _).trans
    by_cases hh : c ≤ m
    · rw [stock_shift _ hh]
      have hl : ‖z+a c‖+(m-c:ℕ) < R := by
        rw [Nat.cast_sub hh]
        linarith only [hz,norm_add_le z (a c),b.size c]
      have he := ih ht hl
      have hw := b.weight (c:=c) (z:=z) (by linarith only [hz,Nat.cast_le (α:=ℝ) |>.mpr hh])
      have hm := mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left hw (by positivity))) (by positivity : 0 ≤ (2:ℝ)^c)
      have hy := pow_le_pow_of_le_one (by positivity : 0 ≤ 2*p)
        (by linarith only [b.low]) hc
      rw [pow_one,mul_pow] at hy
      have hs := mul_le_mul_of_nonneg_right hy
        (by positivity : (0:ℝ) ≤ (1+2*p)^v.length * ‖Complex.exp (f z)‖)
      linarith only [hr,hm,hs]
    · rw [stock_absent _ (lt_of_not_ge hh),add_zero]
      exact hr.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
        (norm_nonneg _))

lemma Profile.stock_at (b : Profile f a R p) (hv : ∀ c ∈ v, 0 < c)
    (hz : ‖z‖+m < R) (hf : f z = 0) (ht : v.length * (32*p) ≤ M) :
    stock (zed f a v z) m ≤ Real.exp M := by
  have hp := b.fee
  have he := b.stock_zed hv hz
  rw [hf,Complex.exp_zero,norm_one,mul_one] at he
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*p)
    (show 1+2*p ≤ Real.exp (2*p) by rw [add_comm];exact Real.add_one_le_exp _) v.length
  rw [←Real.exp_nat_mul] at hu
  exact (he.trans hu).trans (Real.exp_le_exp.mpr (by
    linarith only [ht, mul_nonneg (Nat.cast_nonneg (α:=ℝ) v.length) hp.le]))

end
end Prism

