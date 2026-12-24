import Prism.CapProduct
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma capProd_open (hn : 0 < n) (T b : ℕ) :
    capProd (n+1) T b = capProd n (T+1) b * (1-(b:ℝ)/(T+1:ℝ)) := by
  unfold capProd
  rw [Nat.add_sub_cancel]
  conv_lhs => arg 1; rw [←Nat.sub_add_cancel hn]
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,zero_add,add_assoc,add_comm (1:ℝ)]

lemma capQuot_child (hn : 0 < n) (ht : 0 < T) (inv : Bool) (b : ℕ) :
    capQuot (n+1) (T-flag inv) b =
      capQuot n T b * (1-(b:ℝ)/(T+↑(extraIndex inv n))) := by
  unfold capQuot
  cases inv
  · simp only [flag,extraIndex,Bool.false_eq_true,if_false,Nat.sub_zero]
    split
    · exact capProd_next hn T b
    · exact (zero_mul _).symm
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [flag,extraIndex,if_true,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_zero,add_zero,Nat.cast_succ]
    by_cases hb : b ≤ u
    · rw [if_pos hb,if_pos (by omega : b ≤ u+1),capProd_open hn]
    rw [if_neg hb]
    split
    · have h : b = u+1 := by omega
      rw [h,Nat.cast_succ,div_self (by positivity), sub_self,mul_zero]
    · rw [zero_mul]

lemma free_child (hn : 0 < n) (ht : 0 < T) (inv : Bool) :
    (uncapped (n+1) (T-flag inv):ℝ) =
      uncapped n T * (↑(1-flag inv:ℕ)+(T:ℝ)/n) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hn
  cases inv
  · simp only [flag,Bool.false_eq_true,if_false,Nat.sub_zero,Nat.cast_one,uncapped_next hn]
    field_simp
    ring
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [flag,if_true,Nat.sub_self,Nat.cast_zero,zero_add]
    rw [←mul_div_assoc,eq_div_iff hp.ne',mul_comm,mul_comm (uncapped n _ : ℝ)]
    exact_mod_cast marked_choose hn

lemma norm_child (hn : 0 < n) (ht : 0 < T) (inv : Bool) (m s j : ℕ) :
    normTag (flag inv) m (n+1) (T-flag inv) s j =
      normTag (flag inv) m n T s j *
        ↑(1-(capLoss (flag inv) m s j:ℝ)/(T+↑(extraIndex inv n))) := by
  rw [normTag,normTag,capQuot_child hn ht,Complex.ofReal_mul]


end
end Prism

