import Prism.CapPay
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def Paid (p : ℝ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ s j : ℕ, j ≤ s → ‖F s j‖ ≤ p^s

lemma EndData.parent_pay (g : EndData inv x a k n T m) :
    Paid (toll x) (normTag (flag inv) m n T) := by
  intro s j hj
  rw [normTag,capQuot]
  split
  next hb =>
    have ⟨h1,h2⟩ := capProd_pay g.np hb
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1]
    apply h2.trans
    have ht := g.huge.toll_le (le_refl (500*log x))
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le ht s)
    rw [← exp_nat_mul,exp_le_exp]
    linarith only [g.loss_cost hj]
  next hb =>
    rw [Complex.ofReal_zero,norm_zero]
    exact pow_nonneg g.huge.toll_pos.le _

lemma EndData.child_pay (g : EndData inv x a k n T m) :
    Paid (toll x) (normTag (flag inv) m (n+1) (T-flag inv)) := by
  intro s j hj
  have hp := g.huge.toll_pos
  by_cases hb : capLoss (flag inv) m s j ≤ T
  · rw [norm_child g.np g.tp, norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ (g.parent_pay s j hj)
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr g.tp
    apply abs_le.mpr
    have hh : (capLoss (flag inv) m s j:ℝ)/(T+↑(extraIndex inv n)) ≤ 1 :=
      (div_le_one (by positivity)).mpr ((Nat.cast_le.mpr hb).trans (le_add_of_nonneg_right
        (by positivity)))
    constructor
    · linarith only [hh]
    · exact sub_le_self _ (by positivity)
  · rw [normTag,capQuot,if_neg (by omega),Complex.ofReal_zero,norm_zero]
    exact pow_nonneg hp.le _

lemma normTag_empty (e m n T : ℕ) : normTag e m n T 0 0 = 1 := by
  simp [normTag,capLoss_empty,capQuot,capProd]

variable {p q L : ℝ} {F G : ℕ → ℕ → ℂ}

lemma paid_sum (hc : ∀ d ∈ c, 0 < d) (hp : 0 ≤ p) (hq : p ≤ 1) (hL : 0 ≤ L)
    (hj : j ≤ s) (h : ∀ a b : ℕ, b ≤ a → ‖F a b‖ ≤ L*p^a) :
    ‖tags F c s j‖ ≤ L*p^s * (1+p)^c.length := by
  induction c generalizing s j with
  | nil => simpa only [tags,List.length_nil,pow_zero,mul_one] using h s j hj
  | cons d c ih =>
    have hd := hc d List.mem_cons_self
    have hh := fun l hl ↦ hc l (List.mem_cons_of_mem d hl)
    rw [tags,List.length_cons,pow_succ]
    apply (norm_sub_le _ _).trans
    have ht := (ih hh (show j+1 ≤ s+d by omega)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hq (by omega : s+1 ≤ s+d)) hL)
        (by positivity))
    rw [pow_succ] at ht
    linarith only [ih hh hj,ht]


end
end Prism

