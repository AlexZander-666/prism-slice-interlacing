import Prism.CapPruned
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def exactAmp (inv : Bool) (k n : ℕ) (c : List ℕ) (j : ℕ) (T : ℕ) :=
  edgeCount inv k n c j / (uncapped c.length T:ℝ)

lemma actual_parent (h : Large k v.length) (g : Instance k v w)
    (ht : 0 < edgeT inv k v.length j) :
    (exactAmp inv k v.length v j (edgeT inv k v.length j):ℂ) =
      tags (normTag (flag inv) (edgeM inv k v.length j) v.length (edgeT inv k v.length j)) v 0 0 := by
  have hn : 0 < v.length := by have := (Frame.aspect_of h).large;omega
  have hm := edgeRoom h inv j ht
  have he := norm_count (flag_le inv) (m:=edgeM inv k v.length j) (by omega) g.positive hn
    (edgeT inv k v.length j)
  have hu := Complex.ofReal_ne_zero.mpr (uncapped_pos v.length (edgeT inv k v.length j)).ne'
  rw [exactAmp,edgeWay h,Complex.ofReal_div,Complex.ofReal_natCast,he,Complex.ofReal_natCast]
  rw [Complex.ofReal_natCast] at hu
  rw [mul_div_cancel_left₀ _ hu]

lemma actual_child (h : Large k v.length) (g : Instance k v w)
    (ht : 0 < edgeT inv k v.length j) :
    (exactAmp inv k v.length w j (edgeT inv k v.length j-flag inv):ℂ) =
      tags (normTag (flag inv) (edgeM inv k v.length j) (v.length+1)
        (edgeT inv k v.length j-flag inv)) w 0 0 := by
  have hn : 0 < w.length := by rw [g.length];omega
  have hm := edgeRoom h inv j ht
  have he := norm_count (flag_le inv) (m:=edgeM inv k v.length j) (by omega) g.child_positive hn
    (edgeT inv k v.length j-flag inv)
  have hu := Complex.ofReal_ne_zero.mpr
    (uncapped_pos w.length (edgeT inv k v.length j-flag inv)).ne'
  have hh : edgeT inv k v.length j-flag inv+flag inv*w.length =
      edgeT inv k v.length j+flag inv*v.length := by
    rw [g.length,Nat.mul_succ]
    have := flag_le inv
    omega
  rw [hh] at he
  rw [exactAmp,edgeWay h,Complex.ofReal_div,Complex.ofReal_natCast,he,Complex.ofReal_natCast]
  rw [Complex.ofReal_natCast] at hu
  rw [mul_div_cancel_left₀ _ hu,g.length]

lemma actual_ratio (h : Large k v.length) (g : Instance k v w)
    (ht : 0 < edgeT inv k v.length j) :
    ratio inv k v w j = freeR inv (aspect k v.length) (abscissa inv k v.length j) *
      (exactAmp inv k v.length w j (edgeT inv k v.length j-flag inv) /
        exactAmp inv k v.length v j (edgeT inv k v.length j)) := by
  have hn : 0 < v.length := by have := (Frame.aspect_of h).large;omega
  have hp := uncapped_pos v.length (edgeT inv k v.length j)
  have hf : 0 < ↑(1-flag inv:ℕ) + (edgeT inv k v.length j:ℝ)/v.length :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  rw [ratio,exactAmp,exactAmp,g.length,free_child hn ht,freeR,←edgeT_frac h]
  rw [div_div_div_comm,mul_div_cancel_left₀ _ hp.ne',mul_div_cancel₀ _ hf.ne']


end
end Prism

