import Prism.CapChild
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

/-- Real parameter data at an actual integer index in D5. -/
structure EndData (inv : Bool) (x a : ℝ) (k n T m : ℕ) : Prop where
  frame : Frame x k n
  huge : Huge x
  high : quarter x ≤ a
  size : (T:ℝ) = k*a
  height : (m:ℝ) = a + (flag inv:ℝ)*x

lemma end_data (h : Large k n) (hx : Huge (aspect k n))
    (hj : quarter (aspect k n) ≤ abscissa inv k n j) :
    EndData inv (aspect k n) (abscissa inv k n j) k n (edgeT inv k n j) (edgeM inv k n j) :=
  ⟨Frame.aspect_of h,hx,hj,edgeT_eq h inv j,edgeM_eq h inv j⟩

lemma EndData.ap (g : EndData inv x a k n T m) : 0 < a :=
  g.huge.quarter_pos.trans_le g.high

lemma EndData.two (g : EndData inv x a k n T m) : 2 ≤ a :=
  le_trans (by norm_num) (g.huge.quarter_big.trans g.high)

lemma EndData.tp (g : EndData inv x a k n T m) : 0 < T :=
  Nat.cast_pos (α:=ℝ) |>.mp (g.size.symm ▸ mul_pos g.frame.positive g.ap)

lemma EndData.np (g : EndData inv x a k n T m) : 0 < n :=
  lt_of_lt_of_le (by decide) g.frame.large

lemma EndData.room (g : EndData inv x a k n T m) : 2*flag inv ≤ m := by
  have hh : a ≤ m := g.height.symm ▸ le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) g.huge.pos.le)
  have ht : 2 ≤ m := by exact_mod_cast g.two.trans hh
  have := flag_le inv
  omega

lemma EndData.loss_low (g : EndData inv x a k n T m) (hj : j ≤ s) :
    a*s ≤ 2*(capLoss (flag inv) m s j:ℝ) := by
  have hh : a ≤ m := g.height.symm ▸ le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) g.huge.pos.le)
  have hs : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  rw [capLoss,Nat.cast_sub ((Nat.mul_le_mul g.room hj).trans (Nat.le_add_right _ _))]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hh hs,mul_le_mul_of_nonneg_right g.two hs,
    Nat.cast_le (α:=ℝ) |>.mpr hj,Nat.cast_nonneg (α:=ℝ) j,
    mul_le_mul_of_nonneg_right (by exact_mod_cast (flag_le inv) : (flag inv:ℝ) ≤ 1)
      (Nat.cast_nonneg (α:=ℝ) j)]

lemma EndData.loss_high (g : EndData inv x a k n T m) (hj : j ≤ s) :
    (capLoss (flag inv) m s j:ℝ) ≤ 3*x*a*s := by
  have h1 := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (flag_le inv) : (flag inv:ℝ) ≤ 1) g.huge.pos.le
  have hh : (m:ℝ)+1 ≤ 3*x*a := by
    linarith only [h1,g.height,mul_le_mul_of_nonneg_right g.huge.one g.ap.le,
      mul_le_mul_of_nonneg_left g.two g.huge.pos.le,g.huge.one]
  have he : (capLoss (flag inv) m s j:ℝ) ≤ m*s+(s:ℝ) := by
    exact_mod_cast (Nat.sub_le (m*s+j) (2*flag inv*j)).trans (Nat.add_le_add_left hj _)
  linarith only [he,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) s)]


end
end Prism

