import Prism.GuideTail
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

variable {J l : ℕ} {u : ℝ}

def curveRate (k : ℕ) (x a : ℝ) := k*x/(a*(x+a))
def freq (inv : Bool) (k n j : ℕ) := curveRate k (aspect k n) (abscissa inv k n j)
def freeStep (inv : Bool) (k n j : ℕ) := freeL inv k n (j+1)-freeL inv k n j
def logStep (inv : Bool) (k : ℕ) (v : List ℕ) (j : ℕ) := slope (edgeCount inv k v.length v) j

lemma abscissa_ge (inv : Bool) (k n : ℕ) (hj : 0 < j) : 1 ≤ abscissa inv k n j :=
  (show (1:ℝ) ≤ j by exact_mod_cast hj).trans (le_add_of_nonneg_right (offset_nn _ _ _))

lemma abscissa_le (inv : Bool) (k n : ℕ) (hl : i ≤ j) :
    abscissa inv k n i ≤ abscissa inv k n j := add_le_add_left (Nat.cast_le.mpr hl) _

lemma freq_pos (h : Large k n) (inv : Bool) (hj : 0 < j) : 0 < freq inv k n j :=
  have ha := zero_lt_one.trans_le (abscissa_ge inv k n hj)
  have hk := (Frame.aspect_of h).positive
  have hx := h.aspect_pos
  by unfold freq curveRate;positivity

lemma freq_anti (h : Large k n) (inv : Bool) (hi : 0 < i) (hij : i ≤ j) :
    freq inv k n j ≤ freq inv k n i :=
  have ha := zero_lt_one.trans_le (abscissa_ge inv k n hi)
  have hb := abscissa_le inv k n hij
  have hx := h.aspect_pos
  div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul hb
    (add_le_add_right hb _) (by positivity) (ha.le.trans hb))

lemma freq_width (h : Large k n) (inv : Bool) (hj : 0 < j) :
    freq inv k n j * width k n (abscissa inv k n j) = 1 := by
  have ha := zero_lt_one.trans_le (abscissa_ge inv k n hj)
  have hk := (Frame.aspect_of h).positive
  have hx := h.aspect_pos
  unfold freq curveRate width
  field_simp

lemma Seam.freq_min (s : Seam inv k n J) (hi : 0 < i) (hij : i ≤ J) :
    8 ≤ freq inv k n i := by
  have hp := freq_pos s.large inv s.positive
  apply le_trans _ (freq_anti s.large inv hi hij)
  linarith only [freq_width s.large inv s.positive,mul_le_mul_of_nonneg_left s.small hp.le]

lemma Seam.freq_max (s : Seam inv k n J) (hi : J ≤ i) :
    freq inv k n i ≤ 9 := by
  have hp := freq_pos s.large inv s.positive
  apply le_trans (freq_anti s.large inv s.positive hi)
  linarith only [freq_width s.large inv s.positive,mul_le_mul_of_nonneg_left s.low hp.le]


end
end Prism

