import Prism.CapOnGrid
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def pruned (inv : Bool) (k n : ℕ) (c : List ℕ) (x a : ℝ) (t : ℂ) :=
  if x^10 ≤ k then capAmp inv k n c x t ↑(x/a) else 1

lemma EndData.trunc_parent (g : EndData inv x a k v.length T m) (h : Instance k v w) :
    RelErr (tags (normTag (flag inv) m v.length T) v 0 0)
      (pruned inv k v.length v x a 0) (eta x k) := by
  rw [pruned]
  split
  next hk =>
    have b := g.on_axis.parametric g.frame hk inv
    exact g.parent_pay.lift (end_scale g.huge hk) (g.frame.mother (end_scale g.huge hk) h)
      b.parent (capSheet_zero _ _ _ _ _ _) fun _ _ hj hs ↦ g.on_parent hk hj hs
  next hk =>
    exact g.parent_pay.direct g.huge (le_of_not_ge hk) h.positive (g.frame.len (Nat.le_succ _))
      (normTag_empty _ _ _ _)

lemma EndData.trunc_child (g : EndData inv x a k v.length T m) (h : Instance k v w) :
    RelErr (tags (normTag (flag inv) m (v.length+1) (T-flag inv)) w 0 0)
      (pruned inv k v.length w x a 1) (eta x k) := by
  rw [pruned]
  split
  next hk =>
    have b := g.on_axis.parametric g.frame hk inv
    exact g.child_pay.lift (end_scale g.huge hk) (g.frame.child (end_scale g.huge hk) h)
      b.child (capSheet_zero _ _ _ _ _ _) fun _ _ hj hs ↦ g.on_child hk hj hs
  next hk =>
    exact g.child_pay.direct g.huge (le_of_not_ge hk) h.child_positive (g.frame.len h.length.le)
      (normTag_empty _ _ _ _)

lemma EndData.pruned_parent (g : EndData inv x a k v.length T m) (h : Instance k v w) :
    (pruned inv k v.length v x a 0).im = 0 ∧ 0 < (pruned inv k v.length v x a 0).re := by
  rw [pruned]
  split
  next hk =>
    have b := g.on_axis.parametric g.frame hk inv
    have hr := g.frame.mother (end_scale g.huge hk) h
    exact ⟨(g.real_parent hk).real_amp h.positive,
      b.parent.positive hr (capSheet_zero _ _ _ _ _ _) (g.real_parent hk)⟩
  next => simp

lemma EndData.pruned_child (g : EndData inv x a k v.length T m) (h : Instance k v w) :
    (pruned inv k v.length w x a 1).im = 0 ∧ 0 < (pruned inv k v.length w x a 1).re := by
  rw [pruned]
  split
  next hk =>
    have b := g.on_axis.parametric g.frame hk inv
    have hr := g.frame.child (end_scale g.huge hk) h
    exact ⟨(g.real_child hk).real_amp h.child_positive,
      b.child.positive hr (capSheet_zero _ _ _ _ _ _) (g.real_child hk)⟩
  next => simp


end
end Prism

