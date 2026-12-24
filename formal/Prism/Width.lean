import Prism.Seam
open Real

/-! Explicit scale throughout the two unit intervals on either side of a seam. -/
namespace Prism
noncomputable section

variable {k n J : ℕ} {inv : Bool} {a b u v : ℝ}

lemma width_mono (ha : 0 ≤ a) (hb : a ≤ b) (k n : ℕ) :
    width k n a ≤ width k n b :=
  have hx : 0 ≤ aspect k n := by unfold aspect; positivity
  div_le_div_of_nonneg_right (mul_le_mul hb
    (add_le_add_right (div_le_div_of_nonneg_right hb hx) _)
    (by positivity) (ha.trans hb)) (Nat.cast_nonneg _)

lemma width_step (h : Large k n) (ha : a ≤ (k:ℝ)/8) :
    width k n (a+1) - width k n a ≤ 1/(10:ℝ)^8 :=
  have hk : (10:ℝ)^16 ≤ k := by exact_mod_cast h.layer
  have hx := h.ratio
  have he : 2*a+1 ≤ k := by linarith only [ha,hk]
  have hp : (2*a+1)/aspect k n ≤ (k:ℝ)/10^9 :=
    (div_le_div_of_nonneg_right he h.aspect_pos.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hx)
  have hn : 0 < (k:ℝ) := Nat.cast_pos.mpr h.pos
  by
    rw [width,width,← sub_div,div_le_iff₀ hn]
    rw [show (a+1)*(1+(a+1)/aspect k n)-a*(1+a/aspect k n) =
      1+(2*a+1)/aspect k n by ring]
    linarith only [hk,hp]

lemma Seam.small_a (h : Seam inv k n J) : abscissa inv k n J ≤ (k:ℝ)/8 := by
  linarith only [width_lower h.large (abscissa inv k n J),
    mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg (α:=ℝ) k)]

lemma Seam.close (h : Seam inv k n J) (ha : abscissa inv k n J-1 ≤ a)
    (hb : a ≤ abscissa inv k n J+1) :
    1/8-2/(10:ℝ)^8 ≤ width k n a ∧ width k n a ≤ 1/8+1/(10:ℝ)^8 :=
  have h1 := width_step h.large h.small_a
  have h2 := width_step h.large
    (by linarith only [h.small_a] : abscissa inv k n J-1 ≤ (k:ℝ)/8)
  have hm := width_mono (by linarith only [h.abscissa_min] : 0 ≤ abscissa inv k n J-1) ha k n
  have hn := width_mono (by linarith only [ha,h.abscissa_min]) hb k n
  by
    rw [sub_add_cancel] at h2
    exact ⟨by linarith only [h1,h2,h.next,hm], by linarith only [h.small,h1,hn]⟩

lemma Seam.low (h : Seam inv k n J) : 1/9 ≤ width k n (abscissa inv k n J) :=
  have he := (h.close (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)).1
  le_trans (by norm_num) he


def seamV (inv : Bool) (k n J : ℕ) := endRadius k n (abscissa inv k n J)

lemma Seam.v_pos (h : Seam inv k n J) : 0 < seamV inv k n J :=
  have ha : 0 < abscissa inv k n J := lt_of_lt_of_le (by norm_num) h.abscissa_min
  div_pos ha (add_pos h.large.aspect_pos ha)

lemma Seam.v_lt (h : Seam inv k n J) : seamV inv k n J < 1 :=
  have ha : 0 < abscissa inv k n J := lt_of_lt_of_le (by norm_num) h.abscissa_min
  (div_lt_one (add_pos h.large.aspect_pos ha)).mpr (by linarith only [h.large.aspect_pos])

lemma Large.recover (h : Large k n) : (k:ℝ)*aspect k n = n := by
  rw [aspect,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.pos.ne')]

lemma width_exact (h : Large k n) (ha : 0 < a) :
    (n:ℝ) * endRadius k n a =
    width k n a * ((k:ℝ)^2*(1-endRadius k n a)^2) :=
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.pos
  have hx := h.aspect_pos
  have ht : 0 < aspect k n+a := add_pos hx ha
  by
    rw [← h.recover, endRadius,width]
    field_simp
    ring

lemma Seam.bulk (h : Seam inv k n J) : inBulk k n (seamV inv k n J) :=
  have he := width_exact h.large
    (show 0 < abscissa inv k n J by linarith only [h.abscissa_min])
  have hh := mul_le_mul_of_nonneg_right h.low
    (show 0 ≤ (k:ℝ)^2*(1-endRadius k n (abscissa inv k n J))^2 by positivity)
  by unfold inBulk seamV; linarith only [he,hh]

lemma inBulk.mono (h : inBulk k n u) (hl : u ≤ v) (hh : v ≤ 1) :
    inBulk k n v :=
  have he := pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_sub_left hl 1) 2
  (mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ))).trans
    (h.trans (mul_le_mul_of_nonneg_left hl (by positivity)))

lemma inBulk.between {R : ℕ} (h : Seam false k n J) (g : Seam true k n R)
    (hu : 0 < u) (hl : seamV false k n J ≤ u) (hh : seamV true k n R ≤ u⁻¹) :
    inBulk k n (near u) :=
  if ht : u ≤ 1 then by rw [near_left hu ht]; exact h.bulk.mono hl ht
  else by
    have hp := le_of_not_ge ht
    rw [near_right hu hp]
    exact g.bulk.mono hh ((inv_le_one₀ hu).mpr hp)

end
end Prism
