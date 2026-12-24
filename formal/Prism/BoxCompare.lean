import Prism.BoxMark
open Finset
namespace Prism
noncomputable section
variable {e m n k d l T : ℕ} {v w c : List ℕ} {t : ℤ} {B : ℤ → ℝ}

variable {E : ℤ → ℝ}

lemma box_step_upper (hs : BoxSlope n B) (hB : ∀ t, 0 ≤ B t) (hE : ∀ t, 0 ≤ E t)
    (h0 : E 0 = 0) (h1 : ∀ t, E t ≤ B (t-1) + E (t-1)) (hT : 4*T ≤ n) :
    ((n:ℝ)-2*T) * E T ≤ (T:ℝ) * B T := by
  induction T with
  | zero => simp [h0]
  | succ T ih =>
    have hi := ih (by omega)
    have hu := h1 (T+1)
    have hf := (hs (T+1)).1
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, add_sub_cancel_right] at hu hf
    rw [Nat.cast_succ, Nat.cast_succ]
    have h2 : 2*((T:ℝ)+1) ≤ n := by exact_mod_cast (by omega : 2*(T+1) ≤ n)
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h2), hi, hf, hE T, hB T]

lemma box_step_lower (hs : BoxSlope n B) (hB : ∀ t, 0 ≤ B t)
    (h1 : ∀ t, B (t-1) - B (t-1-1) ≤ E t) (hT : 4*T ≤ n) :
    (T:ℝ) * (n-3*(T:ℝ)) * B T ≤ (n:ℝ)^2 * E T := by
  have ht : 4*(T:ℝ) ≤ n := by exact_mod_cast hT
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have ht0 : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have h2 := (hs (↑T-1)).1
  have h3 := (hs T).2
  simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h2 h3
  have hd : (n:ℝ) * B (↑T-1-1) ≤ 2*T*B (↑T-1) := by
    linarith only [h2, mul_nonneg (show 0 ≤ (n:ℝ)-2*T+4 by linarith) (hB (↑T-1-1)),
      hB (↑T-1)]
  have hl : ((n:ℝ)-2*T) * B (↑T-1) ≤ (n:ℝ)*E T := by
    linarith only [hd, mul_le_mul_of_nonneg_left (h1 T) hn]
  have h4 : 0 ≤ (n:ℝ)-3*T := by linarith
  linarith only [mul_le_mul_of_nonneg_left hl hn, mul_le_mul_of_nonneg_left h3 h4,
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg (T:ℝ))) h4)
      (hB (↑T-1))]


end
end Prism

