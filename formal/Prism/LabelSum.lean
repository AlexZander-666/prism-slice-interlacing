import Prism.Displacement
import Prism.Pair
open Real Finset

/-! Bound all labels at once; the head group is the changed marking. -/
namespace Prism
noncomputable section

variable {k l j n : ℕ} {p A : ℝ} {F G : ℕ → ℕ → ℂ} {c : List ℕ}

structure LabelBound (k : ℕ) (p A : ℝ) (F : ℕ → ℕ → ℂ) : Prop where
  nonneg : 0 ≤ p
  scale : 0 ≤ A
  bound : ∀ l j, 0 < l → 0 < j → l+j ≤ k → ‖F l j‖ ≤ p^j * A

lemma LabelBound.include (h : LabelBound k p A F) : ∀ (c : List ℕ) (l j : ℕ),
    (∀ d ∈ c, 0 < d) → 0 < j → l+j ≤ k →
    ‖labels F c l j‖ ≤ p^j * A * (1+p)^c.length
  | [], l, j, _, hj, hk => by
    rw [labels, List.length_nil, pow_zero, mul_one]
    split
    · rw [norm_zero]; exact mul_nonneg (pow_nonneg h.nonneg _) h.scale
    · exact h.bound _ _ (by omega) hj hk
  | a::c, l, j, hc, hj, hk =>
    have hp := h.nonneg
    have ha := h.scale
    have hd := hc a List.mem_cons_self
    have hc' := fun d (ht : d ∈ c) ↦ hc d (List.mem_cons_of_mem _ ht)
    if hl : l = 0 then by
      rw [hl,labels_empty,norm_zero]; positivity
    else
      have h1 := h.include c l j hc' hj hk
      have h2 := h.include c (l-a) (j+1) hc' (by omega) (by omega)
      by
        rw [labels,List.length_cons,pow_succ]
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma LabelBound.rest (h : LabelBound k p A F) (hk : 0 < k) :
    ∀ (c : List ℕ), (∀ d ∈ c, 0 < d) →
    ‖labels F c k 0 - F k 0‖ ≤ ((1+p)^c.length-1)*A
  | [], _ => by simp [labels,hk.ne']
  | a::c, hc =>
    have hd := hc a List.mem_cons_self
    have hc' := fun d (ht : d ∈ c) ↦ hc d (List.mem_cons_of_mem _ ht)
    have h1 := h.rest hk c hc'
    have h2 := h.include c (k-a) 1 hc' Nat.one_pos (by omega)
    by
      rw [labels,sub_right_comm,List.length_cons, pow_succ]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma LabelBound.head (h : LabelBound k p A F) (hk : 0 < k) :
    ∀ (a : List ℕ), (∀ d ∈ a++c, 0 < d) → (a++c).length ≤ n+1 →
    ‖labels F (a++c) k 0 - labels F c k 0‖ ≤ a.length * (p * A * (1+p)^n)
  | [], _, _ => by simp
  | d::a, hc, hn =>
    have hd := hc d List.mem_cons_self
    have hc' := fun b (ht : b ∈ a++c) ↦ hc b (List.mem_cons_of_mem _ ht)
    have hn' : (a++c).length ≤ n := Nat.le_of_succ_le_succ hn
    have h1 := h.head hk a hc' (by omega)
    have h2 := h.include (a++c) (k-d) 1 hc' Nat.one_pos (by omega)
    have h3 := pow_le_pow_right₀ (le_add_of_nonneg_right h.nonneg : 1 ≤ 1+p) hn'
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3
      (mul_nonneg (pow_nonneg h.nonneg _) h.scale))
    by
      rw [List.cons_append,labels,sub_right_comm,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h4).trans_eq (by ring))

lemma labels_difference (a : ℂ) (F G : ℕ → ℕ → ℂ) :
    ∀ (c : List ℕ) (l j : ℕ),
    labels (fun b s ↦ G b s - a * F b s) c l j =
      labels G c l j - a * labels F c l j
  | [], l, j => by simp only [labels]; split <;> ring
  | d::c, l, j => by
    rw [labels,labels,labels,labels_difference a F G c l j,
      labels_difference a F G c (l-d) (j+1)]
    ring

end
end Prism
