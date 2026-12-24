import Prism.Tags
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {v w : List ℕ} {c d s j m n k i : ℕ}
variable {z : ℂ × ℂ} {f : ℂ × ℂ → ℂ} {p R M : ℝ} {F G : ℕ → ℕ → ℂ}

open Finset

lemma chunk_const (t : ℂ) (m : ℕ) : chunk (C t) m 1 = t := by
  rw [chunk_at_one,sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [coeff_C,if_neg hi]

lemma chunk_shift (A : ℂ⟦X⟧) (d m : ℕ) :
    chunk (X^d*A) m 1 = if d ≤ m then chunk A (m-d) 1 else 0 := by
  rw [chunk_at_one]
  split
  next hd =>
    rw [show m+1=d+(m-d+1) by omega,sum_range_add]
    have hh : ∑ i ∈ range d, coeff i (X^d*A) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [coeff_X_pow_mul',if_neg (not_le.mpr (mem_range.mp hi))]
    rw [hh,zero_add,chunk_at_one]
    exact sum_congr rfl fun i _ ↦ by rw [add_comm d,coeff_X_pow_mul]
  next hd =>
    exact sum_eq_zero fun i hi ↦ by
      rw [mem_range] at hi
      rw [coeff_X_pow_mul',if_neg (by omega)]

def cutTag (f : ℂ × ℂ → ℂ) (m s j : ℕ) :=
  if s ≤ m then Complex.exp (f (tagPos s j)) else 0

lemma tags_cut_zero (hv : ∀ d ∈ v, 0 < d) (hj : j ≤ s) (hs : m < s) :
    tags (cutTag f m) v s j = 0 :=
  (tags_agree hv hj (G:=fun _ _ ↦ 0)
    (fun _ _ ha _ ↦ if_neg (by omega))).trans (tags_zero v s j)

lemma decode_cut (f : ℂ × ℂ → ℂ) (hv : ∀ d ∈ v, 0 < d) (hj : j ≤ s)
    (hs : s ≤ m) :
    tags (cutTag f m) v s j = chunk (zed f tagStep v (tagPos s j)) (m-s) 1 := by
  induction v generalizing s j with
  | nil => rw [tags,zed,chunk_const,cutTag,if_pos hs]
  | cons d v ih =>
    have hp := hv d List.mem_cons_self
    have ht := fun i hi ↦ hv i (List.mem_cons_of_mem d hi)
    rw [tags,zed,chunk_sub,chunk_shift,tagPos_step _ _ hp,ih ht hj hs]
    split
    next hh => rw [ih ht (by omega : j+1 ≤ s+d) (by omega),Nat.sub_sub]
    next hh => rw [tags_cut_zero ht (by omega : j+1 ≤ s+d) (by omega)]

theorem amp_tags (f : ℂ × ℂ → ℂ) (m : ℕ) (hv : ∀ d ∈ v, 0 < d) :
    amp f tagStep v m = tags (cutTag f m) v 0 0 := by
  rw [decode_cut f hv (le_refl 0) (Nat.zero_le m),tagPos_zero,Nat.sub_zero,amp]

end
end Prism

