import Prism.EndVariation
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma Huge.light (h : Huge x) {c : ℝ} (hc : 1000*c ≤ x) {i : ℕ} (hi : 0 < i) :
    c/x^i ≤ 1/1000 := by
  rw [div_le_div_iff₀ (pow_pos h.pos _) (by norm_num),mul_comm,one_mul]
  exact hc.trans (h.higher hi)

lemma Huge.turn_small (h : Huge x) (ha : quarter x ≤ a) :
    (x+a) * (1/x^200 * (x/(a*(a+1)))) ≤ 1/1000 := by
  have hp := h.pos
  have hq := h.quarter_pos.trans_le ha
  have h1 : 1 ≤ a := le_trans (by norm_num) (h.quarter_big.trans ha)
  have hu : x+a ≤ 2*x*a := by
    linarith only [mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_right h.one hq.le]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  apply le_trans _ (h.light (by linarith only [h.hi] : 1000*2 ≤ x) (by decide : 0 < 198))
  field_simp
  linarith only [hq]

lemma Huge.cross_small (h : Huge x) (ha : a ≤ quarter x) :
    (x+a)*(1/x^250) ≤ 1/1000 := by
  have hp := h.pos
  have hu : x+a ≤ 2*x := by linarith only [ha,h.quarter_le]
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans
    ((show 2*x*(1/x^250)=2/x^249 by field_simp).trans_le
      (h.light (by linarith only [h.hi]) (by decide)))

lemma Huge.box_small (h : Huge x) (ha : a ≤ quarter x) (hp : 0 ≤ a) :
    x * (4*(a/x)^2) ≤ 1/100 := by
  have hx := h.pos
  rw [show x * (4*(a/x)^2) = 4*a^2/x by field_simp,div_le_div_iff₀ hx (by norm_num),one_mul]
  have ht : 400 ≤ quarter x^2 := le_trans (by linarith only [h.quarter_big])
    (le_self_pow₀ (by linarith only [h.quarter_big]) (by decide))
  have he := mul_le_mul_of_nonneg_right ht (sq_nonneg (quarter x))
  rw [←pow_add,show 2+2=4 by decide,h.quarter_pow] at he
  linarith only [he,pow_le_pow_left₀ hp ha 2]

lemma Huge.tag_small (h : Huge x) {d : ℝ} (hd : 0 ≤ d) (ha : a ≤ k+d) :
    (x+a)*(8*eta x k) ≤ (1+d)/100 := by
  have hx := h.pos
  have h1 : x+a ≤ (1+d)*(k+x) := by
    linarith only [ha,mul_le_mul_of_nonneg_left h.one hd,mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) k)]
  refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num) (h.eta_pos k).le)).trans ?_
  rw [eta]
  field_simp
  linarith only [h.hi,h.higher (by decide : 0 < 100)]


end
end Prism

