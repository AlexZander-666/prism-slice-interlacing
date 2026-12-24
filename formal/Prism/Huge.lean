import Prism.PositiveAmp
import Prism.Joint
open Real
/-! Common numerical scale for the large-ratio estimates. -/
namespace Prism
noncomputable section
variable {x y R T : ℝ} {k n m i j : ℕ} {v w : List ℕ}

structure Huge (x : ℝ) : Prop where
  lower : 10^64 ≤ x

lemma Huge.one (h : Huge x) : 1 ≤ x := le_trans (by norm_num) h.lower
lemma Huge.pos (h : Huge x) : 0 < x := zero_lt_one.trans_le h.one
lemma Huge.hi (h : Huge x) : 10^12 ≤ x := le_trans (by norm_num) h.lower

def quarter (x : ℝ) := √(√x)
def toll (x : ℝ) := 1/x^500

lemma Huge.quarter_big (h : Huge x) : 10^16 ≤ quarter x :=
  le_sqrt_of_sq_le (le_sqrt_of_sq_le (le_trans (by norm_num) h.lower))

lemma Huge.quarter_pos (h : Huge x) : 0 < quarter x :=
  lt_of_lt_of_le (by norm_num) h.quarter_big

lemma Huge.quarter_pow (h : Huge x) : quarter x^4 = x := by
  rw [quarter,show 4=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt h.pos.le]

lemma Huge.quarter_le (h : Huge x) : quarter x ≤ x :=
  (le_self_pow₀ (show 1 ≤ quarter x by linarith only [h.quarter_big])
    (show 4 ≠ 0 by decide)).trans_eq h.quarter_pow

lemma log_bound_sqrt (hy : 0 ≤ y) : log y ≤ 2*√y := by
  linarith only [log_sqrt hy,log_le_self (sqrt_nonneg y)]

lemma Huge.log_tiny (h : Huge x) : 10^24 * log x ≤ x := by
  have ht := le_sqrt_of_sq_le (le_trans (by norm_num : ((2*10^24:ℝ)^2) ≤ 10^64) h.lower)
  linarith only [mul_le_mul_of_nonneg_right ht (sqrt_nonneg x),sq_sqrt h.pos.le,log_bound_sqrt h.pos.le]

lemma Huge.quarter_log (h : Huge x) : 10^6 * log x ≤ quarter x := by
  have hb := h.quarter_pos.le
  have ht := le_sqrt_of_sq_le (le_trans (by norm_num : ((8*10^6:ℝ)^2) ≤ 10^16)
    h.quarter_big)
  have he := log_pow (quarter x) 4
  rw [h.quarter_pow] at he
  norm_num at he
  linarith only [mul_le_mul_of_nonneg_right ht (sqrt_nonneg (quarter x)),sq_sqrt hb,
    log_bound_sqrt hb,he]

lemma Huge.toll_pos (h : Huge x) : 0 < toll x := one_div_pos.mpr (pow_pos h.pos _)

lemma Huge.pow_le (h : Huge x) (hij : i ≤ j) : x^i ≤ x^j :=
  pow_le_pow_right₀ h.one hij

lemma Huge.at_least (h : Huge x) (i : ℕ) : 1 ≤ x^i := one_le_pow₀ h.one

lemma Huge.higher (h : Huge x) (hi : 0 < i) : x ≤ x^i := le_self_pow₀ h.one hi.ne'

lemma Huge.toll_small (h : Huge x) : toll x ≤ 1/10^6 :=
  one_div_le_one_div_of_le (by norm_num)
    ((le_trans (by norm_num) h.hi).trans (h.higher (by decide)))

lemma Huge.toll_le (h : Huge x) (ht : 500*log x ≤ T) : exp (-T) ≤ toll x := by
  rw [toll,one_div,exp_neg]
  apply inv_anti₀ (pow_pos h.pos _)
  rw [←exp_log (pow_pos h.pos 500), log_pow]
  exact exp_le_exp.mpr (by norm_num;exact ht)

end
end Prism

