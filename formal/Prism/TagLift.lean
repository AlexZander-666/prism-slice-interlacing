import Prism.TagCost
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {p q L R : ℝ} {F G : ℕ → ℕ → ℂ} {f : ℂ × ℂ → ℂ}

lemma Huge.toll_exp (h : Huge x) : exp 1 * toll x ≤ 1 :=
  (mul_le_mul_of_nonneg_right exp_one_lt_three.le h.toll_pos.le).trans
    (by linarith only [h.toll_small])

lemma Scale.negative_cost (sc : Scale x k R)
    (hc : Rate c R (toll x) (rent x k) (cut R)) :
    c.length * (exp 1 * toll x) ≤ (cut R:ℝ)/4 := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show exp 1 ≤ 32 by linarith only [exp_one_lt_three])
      sc.huge.toll_pos.le) (Nat.cast_nonneg (α:=ℝ) c.length)
  linarith only [hh,hc.pay,hc.small,sc.rent_pos]

lemma Scale.amp_min (sc : Scale x k R)
    (hc : Rate c R (toll x) (rent x k) (cut R)) (b : Profile f tagStep R (toll x))
    (hf : f 0 = 0) : exp (-↑(cut R)/4) ≤ ‖amp f tagStep c (cut R)‖ := by
  rw [← b.exp_log hc hf, Complex.norm_exp, exp_le_exp]
  have ht := (Complex.abs_re_le_norm _).trans (b.log_bound hc hf)
  linarith only [(abs_le.mp ht).1,hc.small,sc.fee_tail]

theorem Paid.lift (h : Paid (toll x) F) (sc : Scale x k R)
    (hc : Rate c R (toll x) (rent x k) (cut R)) (b : Profile f tagStep R (toll x))
    (hf : f 0 = 0)
    (hG : ∀ s j : ℕ, j ≤ s → s ≤ cut R → F s j = Complex.exp (f (tagPos s j))) :
    RelErr (tags F c 0 0) (amp f tagStep c (cut R)) (eta x k) := by
  apply RelErr.of_sub (b.nonzero hc hf)
  apply (h.tail hc.positive sc.huge.toll_pos.le sc.huge.toll_exp hG).trans
  have he := (sc.tiny (T:=(cut R:ℝ)/2) (by linarith only [Nat.cast_nonneg (α:=ℝ) (cut R)])).trans
    sc.tight
  apply le_trans _ (mul_le_mul he (sc.amp_min hc b hf) (exp_pos _).le (sc.huge.eta_pos k).le)
  rw [←exp_add,exp_le_exp]
  linarith only [sc.negative_cost hc]


end
end Prism

