import Prism.CapTags
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {p q L R : ℝ} {F G : ℕ → ℕ → ℂ} {f : ℂ × ℂ → ℂ}

lemma Paid.full (h : Paid p F) (hc : ∀ d ∈ c, 0 < d) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hj : j ≤ s) : ‖tags F c s j‖ ≤ p^s*(1+p)^c.length := by
  simpa only [one_mul] using paid_sum hc hp hq (by norm_num : (0:ℝ) ≤ 1) hj
    (fun a b hb ↦ (h a b hb).trans_eq (one_mul _).symm)

lemma Paid.not_empty (h : Paid p F) (hc : ∀ d ∈ c, 0 < d) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ‖tags F c 0 0 - F 0 0‖ ≤ (1+p)^c.length - 1 := by
  induction c with
  | nil => simp [tags]
  | cons d c ih =>
    have hd := hc d List.mem_cons_self
    have hh := fun l hl ↦ hc l (List.mem_cons_of_mem d hl)
    have ht := h.full hh hp hq (show 0+1 ≤ 0+d by omega)
    have he := ht.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp hq (show 1 ≤ 0+d by omega)) (by positivity))
    rw [tags,sub_right_comm, List.length_cons,pow_succ]
    rw [pow_one] at he
    exact (norm_sub_le _ _).trans (by linarith only [ih hh,he])

lemma Paid.tail (h : Paid p F) (hc : ∀ d ∈ c, 0 < d) (hp : 0 ≤ p)
    (hq : exp 1 * p ≤ 1)
    (hG : ∀ s j : ℕ, j ≤ s → s ≤ H → F s j = Complex.exp (f (tagPos s j))) :
    ‖tags F c 0 0 - amp f tagStep c H‖ ≤ exp (-(H:ℝ) + c.length * (exp 1 * p)) := by
  rw [amp_tags _ _ hc,←tags_sub,exp_add,exp_nat_mul]
  have ht : ∀ a b : ℕ, b ≤ a →
      ‖F a b - cutTag f H a b‖ ≤ exp (-(H:ℝ)) * (exp 1*p)^a := by
    intro a b hb
    rw [cutTag]
    split
    next ha =>
      rw [hG a b hb ha,sub_self,norm_zero]
      positivity
    next ha =>
      rw [sub_zero,mul_pow,←mul_assoc,←exp_nat_mul,←exp_add]
      exact (h a b hb).trans (le_mul_of_one_le_left (by positivity)
        (one_le_exp_iff.mpr (by rw [mul_one]; linarith only [show (H:ℝ) ≤ a by exact_mod_cast (by omega : H ≤ a)])))
  have hu := paid_sum hc (by positivity : 0 ≤ exp 1 * p) hq (exp_pos (-(H:ℝ))).le
    (le_refl 0) (F:=fun a b ↦ F a b - cutTag f H a b) ht
  rw [pow_zero,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm];exact add_one_le_exp _) _) (by positivity))


end
end Prism

