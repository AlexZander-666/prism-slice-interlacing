import Prism.Weights
import Prism.Argument
open Finset Real

/-! The negative derivative ratio has a uniform downward step. -/
namespace Prism
noncomputable section

variable {k i : ℕ} {x y : ℝ}

def negD (k i : ℕ) := -(prevWeight (shortW k) k i) / shortW k i

lemma negD_zero (hk : 2 ≤ k) : 0 < negD k 0 := by
  simpa only [negD, prevWeight, if_true, neg_neg] using
    div_pos (shortW_pos hk (show k-1 < k by omega)) (shortW_pos hk (show 0 < k by omega))

lemma negD_succ (k i : ℕ) : negD k (i+1) = -(shortW k i / shortW k (i+1)) := by
  rw [negD, prevWeight, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, neg_div]

lemma quotient_floor (hk : 2 ≤ k) (hi : i < k) (hx : -1 ≤ x) :
    -(1/tiny k) ≤ x / shortW k i :=
  have ht := tiny_pos hk
  have hs := shortW_tiny hk hi
  calc
    _ ≤ -(1 / shortW k i) := neg_le_neg (one_div_le_one_div_of_le ht hs)
    _ = (-1) / shortW k i := (neg_div _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hx (ht.le.trans hs)


lemma negD_order (hk : 2 ≤ k) : RatioOrder (negD k) k (1/2) (tiny k) :=
  have hneg : ∀ i, i+1 < k → negD k (i+1) ≤ -7 :=
    fun i hi ↦ by
      rw [negD_succ]
      linarith only [(shortW_ratio hk hi).1, Nat.cast_nonneg (α := ℝ) i]
  have hgap : ∀ i, i+1 < k → 2*(1/2) ≤ negD k i - negD k (i+1)
    | 0, hi => by linarith [hneg 0 hi, negD_zero hk]
    | i+1, hi => by
      have h1 := (shortW_ratio hk (Nat.lt_of_succ_lt hi)).2
      have h2 := (shortW_ratio hk hi).1
      rw [negD_succ, negD_succ, Nat.cast_add, Nat.cast_one] at *
      linarith only [h1, h2]
  ⟨hgap, fun
    | 0, hi, _ => (Nat.lt_irrefl _ hi).elim
    | i+1, _, hi => by linarith only [hneg i hi],
    fun i hi ↦ quotient_floor hk hi (by
      rw [neg_le_neg_iff, prevWeight]
      split
      · exact (neg_nonpos.mpr (shortW_pos hk (by omega)).le).trans zero_le_one
      · exact shortW_le hk (by omega)),
    by norm_num, by norm_num⟩


lemma negative_half (hk : 2 ≤ k) (r : ℕ) (y : ℝ) :
    -rotSum (spike k r) y 1 = ∑ i ∈ range k, negD k i * shortW k i *
      rotSum (spike k r) (y-1/8) i :=
  have hv := (section_convolution (show 0 < k by omega) r (1/8) y).2
  have he : ∀ i ∈ range k, negD k i * shortW k i = -(prevWeight (shortW k) k i) :=
    fun i hi ↦ div_mul_cancel₀ _ (shortW_pos hk (mem_range.mp hi)).ne'
  by
    rw [hv, ← sum_neg_distrib]
    exact sum_congr rfl fun _ hi ↦ by rw [he _ hi, neg_mul]; rfl

end
end Prism

