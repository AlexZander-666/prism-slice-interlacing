import Prism.RelLog
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def correctionL (inv : Bool) (k : ℕ) (v : List ℕ) (x y : ℝ) :=
  if x^10 ≤ k then (capL inv k v x y).re else 0

def correctionV (inv : Bool) (k : ℕ) (v w : List ℕ) (x y : ℝ) :=
  if x^10 ≤ k then (capV inv k v w x y).re else 0

lemma EndData.log_pruned (g : EndData inv x a k v.length T m) (h : Instance k v w) :
    log ‖pruned inv k v.length v x a 0‖ = correctionL inv k v x (x/a) := by
  unfold pruned correctionL
  split
  next hk =>
    rw [←(g.on_axis.amps g.frame hk h inv).1, Complex.norm_exp,log_exp]
  next => simp

lemma pruned_V (inv : Bool) (k : ℕ) (v w : List ℕ) (x a : ℝ) :
    (pruned inv k v.length w x a 1 / pruned inv k v.length v x a 0).re =
      1+correctionV inv k v w x (x/a) := by
  unfold pruned correctionV
  split
  · rw [capV,Complex.sub_re,Complex.one_re,add_sub_cancel]
  · simp

lemma EndData.pruned_close (g : EndData inv x a k v.length T m) (h : Instance k v w) :
    ‖pruned inv k v.length w x a 1 / pruned inv k v.length v x a 0 - 1‖ ≤ 1 := by
  unfold pruned
  split
  next hk =>
    exact (g.on_axis.amps g.frame hk h inv).2.2.trans
      (one_div_le_one_div_of_le zero_lt_one (g.huge.at_least _) |>.trans_eq one_div_one)
  next => simp


end
end Prism

