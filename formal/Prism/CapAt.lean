import Prism.TagLift
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma EndData.on_axis (g : EndData inv x a k n T m) : Sliver x (x/a) ↑(x/a) :=
  ⟨g.huge,(div_pos g.huge.pos g.ap).le,
    (mul_le_mul_of_nonneg_left g.high (div_pos g.huge.pos g.ap).le).trans_eq
      (div_mul_cancel₀ _ g.ap.ne'),by simp⟩

lemma EndData.inside (g : EndData inv x a k n T m) (hk : x^10 ≤ k) (hj : j ≤ s)
    (hs : s ≤ endH k x) : capLoss (flag inv) m s j < T := by
  have sc := end_scale g.huge hk
  have hh : (s:ℝ) ≤ cut (endR k x) := Nat.cast_le.mpr hs
  have hb : 3*x*s < (k:ℝ) := by
    have hi : 100*(s:ℝ) ≤ endR k x := by linarith only [hh,sc.fit]
    linarith only [mul_le_mul_of_nonneg_right hi g.huge.pos.le,
      end_radius k g.huge,sc.pos]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [g.size]
  linarith only [g.loss_high hj,mul_lt_mul_of_pos_right hb g.ap]

lemma EndData.lenC (g : EndData inv x a k n T m) (hj : j ≤ s) :
    lengthC inv x ↑(x/a) (tagPos s j) * a = (capLoss (flag inv) m s j:ℂ) := by
  have hh := capLoss_eq g.room hj
  have he : (capLoss (flag inv) m s j:ℂ) =
      (m:ℂ)*s+(1-2*(flag inv:ℂ))*j := by exact_mod_cast hh
  have ht : (m:ℂ) = (a:ℂ) + (flag inv:ℂ)*x := by exact_mod_cast g.height
  have ha := Complex.ofReal_ne_zero.mpr g.ap.ne'
  have hx := Complex.ofReal_ne_zero.mpr g.huge.pos.ne'
  rw [he,ht]
  cases inv <;> simp only [lengthC,htC,offC,tagPos,flag,if_true,Bool.false_eq_true,if_false,
    Nat.cast_one,Nat.cast_zero,Complex.ofReal_div] <;> field_simp <;> ring

lemma EndData.at_point (g : EndData inv x a k n T m) (hj : j ≤ s) (i : ℕ) :
    capFrac inv k i x ↑(x/a) (tagPos s j) =
      ↑((capLoss (flag inv) m s j:ℝ)/(T+i:ℝ)) := by
  have ha := Complex.ofReal_ne_zero.mpr g.ap.ne'
  have hx := Complex.ofReal_ne_zero.mpr g.huge.pos.ne'
  have hd : coord k i x ↑(x/a) * a = (T:ℂ)+i := by
    have ht : (T:ℂ) = (k:ℂ)*a := by exact_mod_cast g.size
    rw [ht,coord,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_natCast]
    field_simp
  rw [capFrac, ← mul_div_mul_right _ _ ha, g.lenC hj,hd]
  push_cast
  rfl


end
end Prism

