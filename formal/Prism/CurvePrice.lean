import Prism.Curvature
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma Huge.scale_low (h : Huge x) {u : ℝ} (hp : 0 ≤ u) (hs : u ≤ 2*quarter x) :
    8*10^6*u^3*(x+u) ≤ x^2 := by
  have hb : 0 ≤ quarter x := h.quarter_pos.le
  have hx := h.pos
  have ht : 8*10^6*u^3 ≤ 8*10^6*(2*quarter x)^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs _) (by norm_num)
  have hv : 8*10^6*u^3 ≤ x/2 := by
    have he := mul_le_mul_of_nonneg_right h.quarter_big (pow_nonneg hb 3)
    rw [←pow_succ',h.quarter_pow] at he
    linarith only [he,ht,pow_nonneg hb 3]
  have hu : x+u ≤ 2*x := by linarith only [hs,h.quarter_room,hb]
  exact (mul_le_mul hv hu (by positivity) (by positivity)).trans_eq (by ring)

lemma Huge.low_price (h : Huge x) (hk : 0 < (k:ℝ)) (ha : 0 ≤ a) (hs : a ≤ quarter x) :
    8*k*(a+1)^2/x ≤ curveRate k x (a+1)/10^6 := by
  have hu := h.scale_low (by positivity : 0 ≤ a+1)
    (by linarith only [hs,h.quarter_big] : a+1 ≤ 2*quarter x)
  have hx := h.pos
  unfold curveRate
  field_simp
  linarith only [hu]

lemma Huge.high_price (h : Huge x) (hk : 0 < (k:ℝ)) (ha : quarter x ≤ a) :
    (k/x^200)*(x/(a*(a+1))) ≤ curveRate k x (a+1)/10^6 := by
  have hp := h.quarter_pos.trans_le ha
  have hx := h.pos
  have h1 : 1 ≤ a := le_trans (by norm_num) (h.quarter_big.trans ha)
  have hu : x + (a+1) ≤ 3*x*a := by
    linarith only [mul_le_mul_of_nonneg_left h1 hx.le,mul_le_mul_of_nonneg_right h.one hp.le,h1]
  have hv : 3*10^6*x ≤ x^200 := by
    have ht : 3*10^6 ≤ x^199 := (le_trans (by norm_num) h.hi).trans (h.higher (by decide))
    simpa only [←pow_succ] using mul_le_mul_of_nonneg_right ht hx.le
  unfold curveRate
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_right hv hp.le]

lemma Huge.flat (h : Huge x) (k : ℕ) : 4*eta x k ≤ 1/10^6 := by
  have hx := h.pos
  have he : x ≤ x^100*(k+x) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) k)).trans
      (le_mul_of_one_le_left (by positivity) (h.at_least 100))
  rw [eta,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  linarith only [he,h.hi]


end
end Prism

