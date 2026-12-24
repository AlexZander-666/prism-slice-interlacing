import Prism.CountFloor
open Finset
namespace Prism
noncomputable section
variable {e m n k d l T : ℕ} {v w c : List ℕ} {t : ℤ} {B : ℤ → ℝ}

/-- Free the lower margin but retain the cap and the actual dilation. -/
def floorCount (e m : ℕ) (c : List ℕ) (t : ℤ) : ℝ :=
  ways e m c (t+↑(e*c.length : ℕ))

def floorExtra (e m d : ℕ) (c : List ℕ) (t : ℤ) : ℝ :=
  extra e m d c (t+↑(e*(c.length+1) : ℕ))

def shiftSum (B : ℤ → ℝ) (l : ℕ) (t : ℤ) : ℝ :=
  ∑ i ∈ range (l+1), B (t-i)

def shiftWeight (B : ℤ → ℝ) (l : ℕ) (t : ℤ) : ℝ :=
  ∑ i ∈ range (l+1), (i:ℝ) * B (t-i)

lemma floorCount_nn (e m : ℕ) (c : List ℕ) (t : ℤ) : 0 ≤ floorCount e m c t :=
  Nat.cast_nonneg _

lemma floorExtra_nn (e m d : ℕ) (c : List ℕ) (t : ℤ) : 0 ≤ floorExtra e m d c t :=
  Nat.cast_nonneg _

lemma floorCount_cons (h : 2*e ≤ m*d) (c : List ℕ) :
    floorCount e m (d::c) = shiftSum (floorCount e m c) (m*d-2*e) := by
  funext t
  rw [floorCount, ways_cons, box, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.cast_sum, shiftSum, show m*d-e+1-e=m*d-2*e+1 by omega]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [floorCount, Nat.cast_add, List.length_cons, Nat.mul_succ]
  congr 2
  omega

lemma floorExtra_sum (h : 2*e ≤ m*(d+1)) (c : List ℕ) (t : ℤ) :
    floorExtra e m d c t = ∑ i ∈ range (m*(d+1)-2*e+1),
      (min i (min (m-e) (m*(d+1)-2*e-i)) : ℕ) * floorCount e m c (t-i) := by
  rw [floorExtra, extra, box, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.cast_sum, show m*(d+1)-e+1-e=m*(d+1)-2*e+1 by omega]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.add_sub_cancel_left, show m*(d+1)-e-(e+i)=m*(d+1)-2*e-i by omega,
    floorCount, Nat.mul_succ e, Nat.cast_add, Nat.cast_add,
    show t + (↑(e*c.length:ℕ) + ↑e) - (↑e+↑i) = t - ↑i + ↑(e*c.length:ℕ) by omega]

lemma shiftWeight_steps (hB : ∀ t, 0 ≤ B t) (hl : 1 ≤ l) (t : ℤ) :
    shiftSum B l (t-1) - shiftWeight B l (t-1) ≤ shiftWeight B l t ∧
    shiftWeight B l t ≤ shiftSum B l (t-1) + shiftWeight B l (t-1) := by
  have hs : shiftWeight B l t + ((l:ℝ)+1)*B (t-1-l) =
      shiftSum B l (t-1) + shiftWeight B l (t-1) := by
    unfold shiftWeight shiftSum
    conv_lhs => lhs; rw [sum_range_succ']
    rw [← sum_add_distrib, sum_range_succ, Nat.cast_zero, zero_mul, add_zero, add_mul, one_mul,
      add_comm ((l:ℝ)*_)]
    congr 1
    exact sum_congr rfl fun i _ ↦ by
      rw [Nat.cast_succ, Nat.cast_succ, ← sub_sub, sub_right_comm, add_mul, one_mul, add_comm]
  have he : (l:ℝ) * B (t-1-l) ≤ shiftWeight B l (t-1) :=
    single_le_sum (f := fun i : ℕ ↦ (i:ℝ) * B (t-1-i))
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (hB _)) (self_mem_range_succ l)
  have hb := hB (t-1-l)
  have hle := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ l by exact_mod_cast hl) hb
  constructor <;> linarith only [hb, he, hs, hle]


end
end Prism

