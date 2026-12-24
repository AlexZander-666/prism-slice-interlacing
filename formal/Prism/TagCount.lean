import Prism.SmallTotals
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def capLoss (e m s j : ℕ) : ℕ := m*s+j-2*e*j

lemma capLoss_eq (he : 2*e ≤ m) (hj : j ≤ s) :
    (capLoss e m s j:ℤ) = (m:ℤ)*s+(1-2*(e:ℤ))*j := by
  have hh := Nat.mul_le_mul he hj
  rw [capLoss,Nat.cast_sub (by omega)]
  push_cast
  ring

lemma capLoss_add (he : 2*e ≤ m) (hj : j ≤ s) (hd : 0 < d) :
    (capLoss e m (s+d) (j+1):ℤ) = (capLoss e m s j:ℤ) + ↑(m*d-e+1:ℕ) - ↑e := by
  have hd' := he.trans (Nat.le_mul_of_pos_right _ hd)
  rw [capLoss_eq he (by omega),capLoss_eq he hj, Nat.cast_add, Nat.cast_add,
    Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

def freeTag (e m n : ℕ) (T : ℤ) (s j : ℕ) : ℂ :=
  mixed e m [] n (T - capLoss e m s j)

lemma tags_mixed (h : e ≤ 1) (he : 2*e ≤ m) (hc : ∀ d ∈ c, 0 < d) (hj : j ≤ s)
    (r : ℕ) (t : ℤ) :
    tags (freeTag e m (r+c.length) t) c s j =
      (mixed e m c r (t+↑(e*c.length:ℕ)-capLoss e m s j):ℂ) := by
  induction c generalizing r s j with
  | nil => simp [tags,freeTag]
  | cons d c ih =>
    have hd := hc d List.mem_cons_self
    have hh := fun l hl ↦ hc l (List.mem_cons_of_mem d hl)
    rw [tags, List.length_cons, show r+(c.length+1) = r+1+c.length by omega,
      ih hh hj,ih hh (show j+1 ≤ s+d by omega),mixed_cons h,Complex.ofReal_sub,
      capLoss_add he hj hd,Nat.mul_succ e,Nat.cast_add]
    congr 3 <;> omega

lemma capLoss_empty (e m : ℕ) : capLoss e m 0 0 = 0 := by simp [capLoss]

theorem ways_tags (h : e ≤ 1) (he : 2*e ≤ m) (hc : ∀ d ∈ c, 0 < d) (T : ℕ) :
    (ways e m c ↑(T + e*c.length:ℕ) : ℂ) = tags (freeTag e m c.length T) c 0 0 := by
  simpa only [Nat.zero_add, capLoss_empty, Nat.cast_zero, sub_zero,mixed,Complex.ofReal_natCast,
    Nat.cast_add] using (tags_mixed h he hc (le_refl 0) 0 T).symm

end
end Prism

