import Prism.BoxFirst
open Finset
namespace Prism
noncomputable section
variable {e m n k d l T : ℕ} {v w c : List ℕ} {t : ℤ} {B : ℤ → ℝ}

/-- The two signed first-difference bounds hold even on an empty or negative fibre. -/
def BoxSlope (n : ℕ) (B : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, ((n:ℝ)-t+1) * B (t-1) ≤ (t:ℝ) * B t ∧
    (t:ℝ) * B t ≤ ((n:ℝ)+t-1) * B (t-1)

lemma BoxSlope.shift (hs : BoxSlope n B) (hB : ∀ t, 0 ≤ B t) (hl : 1 ≤ l) :
    BoxSlope (n+1) (shiftSum B l) := by
  intro t
  have hx := shiftWeight_steps hB hl t
  have h1 : ((n:ℝ)-t+1) * shiftSum B l (t-1) + shiftWeight B l (t-1) ≤
      (t:ℝ) * shiftSum B l t - shiftWeight B l t := by
    simp only [shiftSum, shiftWeight, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have ht := (hs (t-i)).1
    rw [Int.cast_sub, Int.cast_natCast, sub_right_comm t (i:ℤ)] at ht
    linarith only [ht]
  have h2 : (t:ℝ) * shiftSum B l t - shiftWeight B l t ≤
      ((n:ℝ)+t-1) * shiftSum B l (t-1) - shiftWeight B l (t-1) := by
    simp only [shiftSum, shiftWeight, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have ht := (hs (t-i)).2
    rw [Int.cast_sub, Int.cast_natCast, sub_right_comm t (i:ℤ)] at ht
    linarith only [ht]
  rw [Nat.cast_succ]
  constructor
  · linarith only [h1, hx.1]
  · linarith only [h2, hx.2]

theorem floorCount_slope (h : Room e m c) : BoxSlope c.length (floorCount e m c) := by
  induction c with
  | nil =>
    intro t
    simp only [floorCount, ways, fibre, List.length_nil, Nat.mul_zero, Nat.cast_zero,
      add_zero, apply_ite Finset.card, card_singleton, card_empty]
    by_cases ht : t = 0
    · simp [ht]
    by_cases hu : t-1 = 0
    · rw [sub_eq_zero.mp hu]; norm_num
    simp [ht, hu]
  | cons d c ih =>
    have h1 := h d List.mem_cons_self
    have h2 := ih fun _ hd ↦ h _ (List.mem_cons_of_mem _ hd)
    rw [floorCount_cons (by omega : 2*e ≤ m*d)]
    exact h2.shift (floorCount_nn _ _ _) (by omega)

end
end Prism

