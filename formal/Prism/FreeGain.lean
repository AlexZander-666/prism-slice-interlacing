import Prism.FreeChange
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma gain_factor (h : Large k n) (ha : 0 < a) :
    a/(a+1) * curveRate k (aspect k n) a =
      (k:ℝ) * (k*(n:ℝ)/((k*a+k)*(k*a+n))) := by
  have hx := h.aspect_pos
  have hk := (Frame.aspect_of h).positive
  rw [←h.recover,curveRate]
  field_simp
  ring

lemma freeStep_drop (h : Large k n) (inv : Bool) (j : ℕ) :
    let a := abscissa inv k n (j+1)
    99/100 * (a/(a+1)) * freq inv k n (j+1) ≤
      freeStep inv k n j - freeStep inv k n (j+1) := by
  have ha := zero_lt_one.trans_le <| abscissa_ge inv k n (Nat.succ_pos j)
  apply le_trans _ (freeStep_min h inv j)
  rw [edgeT_eq h,freq,mul_assoc,gain_factor h ha,mul_left_comm (99/100:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [←mul_div_assoc,mul_left_comm (99/100:ℝ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [h.size100] : 99/100*(n:ℝ) ≤ n-1)
      (Nat.cast_nonneg _)) (by positivity)

lemma early_rate (h : Large k n) (ha : 1 ≤ a) (hl : a ≤ 100) :
    20 ≤ curveRate k (aspect k n) a := by
  have hx := h.aspect_pos
  have hp := zero_lt_one.trans_le ha
  have hk : 10^16 ≤ (k:ℝ) := by exact_mod_cast h.layer
  have he := mul_le_mul hl
    (show aspect k n + a ≤ 2*aspect k n by linarith only [hl,h.ratio])
    (add_nonneg hx.le hp.le) (by norm_num)
  rw [curveRate,le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hk hx.le,hx]

lemma gain_size {G : ℝ} (ha : 1 ≤ a) (hg : 8 ≤ G)
    (he : a ≤ 100 → 20 ≤ G) :
    7 + 2*((1+G)/10^6) ≤ 99/100*(a/(a+1))*G := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hG : 0 ≤ G := by linarith
  rcases le_total a 100 with hu|hu
  · have hh : 1/2 ≤ a/(a+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hh hG,he hu]
  · have hh : 99/100 ≤ a/(a+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hh hG,hg]

end
end Prism

