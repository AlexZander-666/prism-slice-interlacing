import Prism.BoxRatio
open Real
open Finset
namespace Prism
noncomputable section
variable {e m n k d l T : ℕ} {v w c : List ℕ} {t : ℤ} {B : ℤ → ℝ}


lemma uncapped_pos (n T : ℕ) : 0 < (uncapped n T:ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))

lemma uncapped_step (hn : 0 < n) (T : ℕ) :
    (uncapped n (T+1):ℝ) * (T+1:ℝ) = (uncapped n T:ℝ) * (T+n:ℝ) := by
  have h : uncapped n (T+1) * (T+1) = uncapped n T * (T+n) := by
    rw [uncapped, uncapped, show T+1+(n-1) = T+(n-1)+1 by omega,
      ← Nat.add_one_mul_choose_eq, show T+(n-1)+1 = T+n by omega, mul_comm]
  exact_mod_cast h

lemma uncapped_log_step (hn : 0 < n) (T : ℕ) :
    log (uncapped n (T+1)) - log (uncapped n T) = log ((T+n:ℝ)/(T+1:ℝ)) := by
  rw [← log_div (uncapped_pos _ _).ne' (uncapped_pos _ _).ne']
  apply congrArg log
  exact (div_eq_div_iff (uncapped_pos _ _).ne' (by positivity)).mpr
    ((uncapped_step hn T).trans (mul_comm _ _))

lemma choose_log_step (ht : T < n) :
    log (n.choose (T+1)) - log (n.choose T) = log (((n:ℝ)-T)/(T+1:ℝ)) := by
  have h1 : 0 < (n.choose T:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht.le)
  have h2 : 0 < (n.choose (T+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  rw [← log_div h2.ne' h1.ne']
  apply congrArg log
  apply (div_eq_div_iff h1.ne' (by positivity)).mpr
  rw [mul_comm ((n:ℝ)-T), ← Nat.cast_sub ht.le]
  exact_mod_cast Nat.choose_succ_right_eq n T

lemma free_step_small {s N : ℝ} (hn : 0 < N) (hs : 0 ≤ s) (ht : 4*s ≤ N) :
    log ((s+N)/(s+1)) - log ((N-s)/(s+1)) ≤ 4*s/N := by
  have hp : 0 < N-s := by linarith
  rw [← log_div (by positivity) (by positivity), div_div_div_cancel_right₀ (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr ht), mul_nonneg hs hn.le]

theorem free_cost (hn : 0 < n) (hT : 4*T ≤ n) :
    log (uncapped n T) - log (n.choose T) ≤ 4*(T:ℝ)^2/n := by
  induction T with
  | zero => simp [uncapped]
  | succ t ih =>
    have hi := ih (by omega)
    have hf := free_step_small (Nat.cast_pos.mpr hn) (Nat.cast_nonneg t)
      (by exact_mod_cast (by omega : 4*t ≤ n))
    rw [← uncapped_log_step hn, ← choose_log_step (by omega)] at hf
    rw [Nat.cast_succ]
    have h1 : 4*(t:ℝ)^2/n + 4*t/n ≤ 4*((t:ℝ)+1)^2/n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)
    linarith only [hi,hf,h1]


end
end Prism

