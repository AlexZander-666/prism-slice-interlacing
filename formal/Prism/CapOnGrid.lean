import Prism.CapAt
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma EndData.factor (g : EndData inv x a k n T m) (hk : x^10 ≤ k) (hj : j ≤ s)
    (hs : s ≤ endH k x) (i : ℕ) :
    Complex.exp (capLog inv k i x ↑(x/a) (tagPos s j)) =
      ↑(1-(capLoss (flag inv) m s j:ℝ)/(T+i:ℝ)) := by
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr g.tp
  have hb := (Nat.cast_lt (α:=ℝ) |>.mpr (g.inside hk hj hs)).trans_le
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) i))
  have he : 0 < 1-(capLoss (flag inv) m s j:ℝ)/(T+i:ℝ) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr hb)
  rw [capLog,g.at_point hj,←Complex.ofReal_one,←Complex.ofReal_sub]
  exact Complex.exp_log (Complex.ofReal_ne_zero.mpr he.ne')

lemma EndData.on_parent (g : EndData inv x a k n T m) (hk : x^10 ≤ k) (hj : j ≤ s)
    (hs : s ≤ endH k x) :
    normTag (flag inv) m n T s j =
      Complex.exp (capSheet inv k n x ↑(x/a) 0 (tagPos s j)) := by
  rw [normTag,capQuot,if_pos (g.inside hk hj hs).le,capProd,Complex.ofReal_prod,
    capSheet,zero_mul,add_zero,Complex.exp_sum]
  exact prod_congr rfl fun i _ ↦ (g.factor hk hj hs (i+1)).symm

lemma EndData.on_child (g : EndData inv x a k n T m) (hk : x^10 ≤ k) (hj : j ≤ s)
    (hs : s ≤ endH k x) :
    normTag (flag inv) m (n+1) (T-flag inv) s j =
      Complex.exp (capSheet inv k n x ↑(x/a) 1 (tagPos s j)) := by
  rw [norm_child g.np g.tp,g.on_parent hk hj hs,capSheet,zero_mul,add_zero,capSheet,
    one_mul,Complex.exp_add,g.factor hk hj hs]

lemma EndData.real_parent (g : EndData inv x a k n T m) (hk : x^10 ≤ k) :
    GridReal (capSheet inv k n x ↑(x/a) 0) (endH k x) := by
  intro s j hj hs
  rw [←g.on_parent hk hj hs, normTag, Complex.ofReal_im]

lemma EndData.real_child (g : EndData inv x a k n T m) (hk : x^10 ≤ k) :
    GridReal (capSheet inv k n x ↑(x/a) 1) (endH k x) := by
  intro s j hj hs
  rw [←g.on_child hk hj hs, normTag, Complex.ofReal_im]


end
end Prism

