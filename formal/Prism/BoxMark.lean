import Prism.BoxFlow
open Finset
namespace Prism
noncomputable section
variable {e m n k d l T : ℕ} {v w c : List ℕ} {t : ℤ} {B : ℤ → ℝ}

lemma shiftSum_le (hB : ∀ t, 0 ≤ B t) (l : ℕ) (t : ℤ) :
    shiftSum B l t ≤ B t + shiftSum B l (t-1) := by
  unfold shiftSum
  conv_lhs => rw [sum_range_succ']
  rw [Nat.cast_zero, sub_zero, add_comm, sum_range_succ]
  refine add_le_add le_rfl ?_
  simp only [Nat.cast_succ, ← sub_sub, sub_right_comm t _ 1]
  exact le_add_of_nonneg_right (hB _)

lemma floorExtra_le (h : 2*e ≤ m*(d+1)) (c : List ℕ) (t : ℤ) :
    floorExtra e m d c t ≤ floorCount e m ((d+1)::c) (t-1) + floorExtra e m d c (t-1) := by
  rw [floorExtra_sum h, floorExtra_sum h, floorCount_cons h, shiftSum, ← sum_add_distrib]
  conv_lhs => rw [sum_range_succ']
  rw [Nat.min_eq_left (Nat.zero_le _), Nat.cast_zero, zero_mul, add_zero, sum_range_succ]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ ↦ ?_) (add_nonneg (floorCount_nn _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (floorCount_nn _ _ _ _)))
  rw [Nat.cast_succ (n := i), ← sub_sub, sub_right_comm t (i:ℤ), ← one_add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (floorCount_nn _ _ _ _)
  exact_mod_cast (show min (i+1) (min (m-e) (m*(d+1)-2*e-(i+1))) ≤
    1 + min i (min (m-e) (m*(d+1)-2*e-i)) by omega)

lemma floorExtra_ge (hd : 0 < d) (hm : e+1+e ≤ m) (c : List ℕ) (t : ℤ) :
    floorCount e m ((d+1)::c) (t-1) - floorCount e m ((d+1)::c) (t-1-1) ≤
      floorExtra e m d c t := by
  have h : 2*e ≤ m*(d+1) :=
    le_trans (by omega : 2*e ≤ m) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h1 : floorCount e m c (t-1) ≤ floorExtra e m d c t := by
    rw [floorCount, floorExtra, Nat.cast_le, show t-1 + ↑(e*c.length:ℕ) =
      t+↑(e*(c.length+1):ℕ)-↑(e+1:ℕ) by rw [Nat.mul_succ]; omega]
    exact extra_lower hd hm c _
  rw [floorCount_cons h]
  exact le_trans (sub_le_iff_le_add.mpr (shiftSum_le (floorCount_nn e m c) _ _)) h1


end
end Prism

