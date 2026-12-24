import Prism.CoreMoves
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

variable {P Q α : ℂ} {B : ℝ}

lemma Transport.remainder (h : Transport k r P Q) (hb : 0 ≤ B) (hk : 0 < (k:ℝ))
    (hz : ‖z‖ ≤ 2*k*B) : ‖(Q-P)*z‖ ≤ 1/10000 * allowance r * (r*B) := by
  have hr := zero_lt_one.trans_le h.level
  have ht := h.relative.diff.trans (mul_le_mul_of_nonneg_left h.bound (by positivity))
  rw [norm_mul]
  apply (mul_le_mul ht hz (norm_nonneg _) (by unfold allowance;positivity)).trans
  have hp : 0 < allowance r := exp_pos _
  field_simp
  linarith only [hb]

lemma Transport.pair (h : Transport k r P Q) (hb : 0 ≤ B) (hk : 0 < (k:ℝ))
    (hz : ‖z‖ ≤ 2*k*B) (hu : ‖z-α‖ ≤ r*B) :
    ‖Q*z-α*P‖ ≤ 11/10 * r * allowance r * B := by
  have ht := mul_le_mul h.bound hu (norm_nonneg _) (exp_pos _).le
  rw [show Q*z-α*P = P*(z-α)+(Q-P)*z by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hr := zero_lt_one.trans_le h.level
  have hp : 0 < allowance r := exp_pos _
  linarith only [ht,h.remainder hb hk hz,show 0 ≤ allowance r * r * B by positivity]

lemma allowance_one : allowance 1 ≤ 2 := by
  apply le_trans _ ((exp_scale (by norm_num : (0:ℝ) ≤ 1) le_rfl).trans (by norm_num : (1:ℝ)+1≤2))
  rw [allowance,exp_le_exp]; norm_num

lemma Transport.pair_main (h : Transport k 1 P Q) (hb : 0 ≤ B) (hk : 0 < (k:ℝ))
    (hz : ‖z‖ ≤ 2*k*B) (hu : ‖z-α‖ ≤ B) :
    ‖(Q*z-α*P)-(z-α)‖ ≤ 1/1000 * B := by
  have ht := mul_le_mul (h.main rfl) hu (norm_nonneg _) (by norm_num)
  rw [show Q*z-α*P-(z-α) = (P-1)*(z-α)+(Q-P)*z by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith only [ht,h.remainder hb hk hz,mul_le_mul_of_nonneg_right allowance_one hb,hb]


end
end Prism

