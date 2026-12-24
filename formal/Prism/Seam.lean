import Prism.Direct
open Real

/-! Select both large-k seams by a discrete maximum. -/
namespace Prism
noncomputable section

variable {k n J : ℕ} {inv : Bool} {a x y : ℝ}

structure Large (k n : ℕ) : Prop where
  layer : 10^16 ≤ k
  ratio : 10^9 ≤ aspect k n

lemma Large.pos (h : Large k n) : 0 < k := lt_of_lt_of_le (by norm_num) h.layer
lemma Large.level (h : Large k n) : 2 ≤ k := le_trans (by norm_num) h.layer
lemma Large.aspect_pos (h : Large k n) : 0 < aspect k n := lt_of_lt_of_le (by norm_num) h.ratio
lemma Large.length (h : Large k n) : 10^9*k ≤ n :=
  have hp := h.ratio
  by
    rw [aspect,le_div_iff₀ (Nat.cast_pos.mpr h.pos)] at hp
    exact_mod_cast hp

lemma Large.triple (h : Large k n) : 3*k ≤ n :=
  (Nat.mul_le_mul_right k (by norm_num : 3 ≤ 10^9)).trans h.length

def offset (inv : Bool) (k n : ℕ) := (residue inv k n:ℝ)/k

def abscissa (inv : Bool) (k n j : ℕ) := (j:ℝ)+offset inv k n

def width (k n : ℕ) (a : ℝ) := a*(1+a/aspect k n)/k

def endRadius (k n : ℕ) (a : ℝ) := a/(aspect k n+a)

lemma offset_nn (inv : Bool) (k n : ℕ) : 0 ≤ offset inv k n := by unfold offset; positivity

lemma Large.offset_lt (h : Large k n) (inv : Bool) : offset inv k n < 1 :=
  (div_lt_one (Nat.cast_pos.mpr h.pos)).mpr (Nat.cast_lt.mpr (residue_lt inv h.level h.triple))

lemma abscissa_range (h : Large k n) (inv : Bool) (j : ℕ) :
    (j:ℝ) ≤ abscissa inv k n j ∧ abscissa inv k n j < j+1 :=
  ⟨le_add_of_nonneg_right (offset_nn _ _ _), add_lt_add_right (h.offset_lt inv) _⟩

lemma abscissa_succ (inv : Bool) (k n j : ℕ) :
    abscissa inv k n (j+1) = abscissa inv k n j+1 := by
  rw [abscissa,abscissa,Nat.cast_add,Nat.cast_one, add_right_comm]

lemma width_lower (h : Large k n) (a : ℝ) : a ≤ k * width k n a :=
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr h.pos
  have he := div_nonneg (sq_nonneg a) h.aspect_pos.le
  by rw [width,mul_div_cancel₀ _ hp.ne',mul_add,mul_one,←mul_div_assoc,←sq]
     exact le_add_of_nonneg_right he


structure Seam (inv : Bool) (k n J : ℕ) : Prop where
  large : Large k n
  high : 10^6 ≤ J
  small : width k n (abscissa inv k n J) ≤ 1/8
  next : 1/8 < width k n (abscissa inv k n J+1)

lemma width_index (h : Large k n) (hs : width k n (abscissa inv k n J) ≤ 1/8) :
    8*J ≤ k :=
  have he := ((abscissa_range h inv J).1.trans (width_lower h _)).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  by exact_mod_cast (show 8*(J:ℝ) ≤ k by linarith only [he])

lemma width_start (h : Large k n) (inv : Bool) :
    width k n (abscissa inv k n (10^6)) ≤ 1/8 :=
  let a := abscissa inv k n (10^6)
  have hh := abscissa_range h inv (10^6)
  have h1 : a < 10^6+1 := by exact_mod_cast hh.2
  have h2 : 0 ≤ a := le_trans (Nat.cast_nonneg _) hh.1
  have he : a/aspect k n ≤ 1 := (div_le_one h.aspect_pos).mpr
    (by linarith only [h1,h.ratio])
  have hs := mul_le_mul_of_nonneg_left he h2
  have hk : (10:ℝ)^16 ≤ k := by exact_mod_cast h.layer
  (div_le_iff₀ (Nat.cast_pos.mpr h.pos)).mpr (by
    change a*(1+a/aspect k n) ≤ _
    linarith only [hs,h1,hk])

theorem Large.find_seam (h : Large k n) (inv : Bool) : ∃ J, Seam inv k n J :=
  let P : ℕ → Prop := fun j ↦ width k n (abscissa inv k n j) ≤ 1/8
  letI : DecidablePred P := fun _ ↦ Classical.propDecidable _
  let J := Nat.findGreatest P k
  have h0 : 10^6 ≤ k := le_trans (by norm_num) h.layer
  have h1 : P (10^6) := width_start h inv
  have hs : P J := Nat.findGreatest_spec h0 h1
  have hj : 8*J ≤ k := width_index h hs
  have he : ¬P (J+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self J) (by omega : J+1 ≤ k)
  ⟨J,h,Nat.le_findGreatest h0 h1,hs,by
    rw [← abscissa_succ]
    exact lt_of_not_ge he⟩

lemma Seam.index (h : Seam inv k n J) : 8*J ≤ k := width_index h.large h.small

lemma Seam.positive (h : Seam inv k n J) : 0 < J :=
  lt_of_lt_of_le (by norm_num) h.high

lemma Seam.abscissa_min (h : Seam inv k n J) : 10^6 ≤ abscissa inv k n J :=
  le_trans (by exact_mod_cast h.high) (abscissa_range h.large inv J).1

end
end Prism
