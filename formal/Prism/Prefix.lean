import Prism.Counts
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

open Finset
namespace Prism

/-- Sequences indexed also at negative totals, with no mass there. -/
def Causal (f : ℤ → ℝ) : Prop := ∀ t : ℤ, t < 0 → f t = 0

/-- Introduce one unbounded coordinate. -/
def prefixSum (f : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ i ∈ range (t+1).toNat, f i

variable {f g : ℤ → ℝ} {a b t : ℤ}

lemma prefix_causal (f : ℤ → ℝ) : Causal (prefixSum f) :=
  fun t ht ↦ by simp [prefixSum, Int.toNat_of_nonpos (show t+1 ≤ 0 from ht)]

lemma prefix_step (hf : Causal f) (t : ℤ) :
    prefixSum f t - prefixSum f (t-1) = f t :=
  if h : t < 0 then by
    simp only [prefix_causal f t h, prefix_causal f (t-1) (sub_neg.mpr (h.trans zero_lt_one)),
      hf t h, sub_self]
  else
    have hn : 0 ≤ t := le_of_not_gt h
    have ht : (t+1).toNat = t.toNat + 1 := by omega
    by simp [prefixSum, ht, sum_range_succ, Int.toNat_of_nonneg hn]

lemma integrate_difference (hf : Causal f) (hg : ∀ i : ℤ, g i = f i - f (i-1))
    (t : ℤ) : prefixSum g t = f t :=
  if h : t < 0 then (prefix_causal g t h).trans (hf t h).symm
  else
    have hn : 0 ≤ t + 1 := by omega
    have hs := sum_range_sub (fun i : ℕ ↦ f ((i : ℤ)-1)) (t+1).toNat
    by simpa [prefixSum, hg, Int.toNat_of_nonneg hn, hf (-1) neg_one_lt_zero] using hs

lemma shift_pair (hf : Causal f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ i : ℤ, g i = f (i-a) - f (i-b)) (t : ℤ) :
    prefixSum g t = prefixSum f (t-a) - prefixSum f (t-b) :=
  integrate_difference (f := fun i ↦ prefixSum f (i-a) - prefixSum f (i-b))
    (fun i hi ↦ by simp only [prefix_causal f _ (sub_neg.mpr (hi.trans_le ha)),
      prefix_causal f _ (sub_neg.mpr (hi.trans_le hb)), sub_self])
    (fun i ↦ by
      rw [hg, sub_right_comm i 1 a, sub_right_comm i 1 b, sub_sub_sub_comm,
        prefix_step hf, prefix_step hf]) t

lemma range_prefix (hf : Causal f) (n : ℕ) (t : ℤ) :
    ∑ y ∈ range n, f (t-y) = prefixSum f t - prefixSum f (t-n) := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, ← sub_sub,
    prefix_step hf] using sum_range_sub' (fun i : ℕ ↦ prefixSum f (t-i)) n

/-- Free coordinates in front of the capped ones, with the raw total unchanged. -/
def mixed (e m : ℕ) (c : List ℕ) : ℕ → ℤ → ℝ
  | 0 => fun t ↦ (ways e m c t : ℝ)
  | r+1 => prefixSum (mixed e m c r)

lemma mixed_causal (e m : ℕ) (c : List ℕ) : ∀ r, Causal (mixed e m c r)
  | 0 => fun t ht ↦
    have h : fibre e m c t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ys hy ↦
        (not_le.mpr ht) (((mem_fibre e m c ys t).mp hy).2 ▸ Int.natCast_nonneg ys.sum)
    by simp [mixed, ways, h]
  | _+1 => prefix_causal _

lemma box_prefix {m d e : ℕ} (h : e ≤ m*d-e+1) (hf : Causal f) (t : ℤ) :
    (∑ y ∈ box e m d, f (t-y)) =
      prefixSum f (t-e) - prefixSum f (t-↑(m*d-e+1 : ℕ)) := by
  rw [box, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ h, range_prefix hf,
    range_prefix hf, sub_sub_sub_cancel_left]

/-- Eliminate one cap. This identity remains valid for the empty interval of an
    interior coordinate when m = d = 1. -/
lemma mixed_cons {e m d : ℕ} (h : e ≤ 1) (c : List ℕ) : ∀ r t,
    mixed e m (d :: c) r t =
    mixed e m c (r+1) (t-e) - mixed e m c (r+1) (t-↑(m*d-e+1 : ℕ))
  | 0, t => by
    simpa only [mixed, ways_cons, Nat.cast_sum] using
      box_prefix (m := m) (d := d) (e := e) (by omega) (mixed_causal e m c 0) t
  | r+1, t =>
    shift_pair (mixed_causal e m c (r+1)) (Int.natCast_nonneg e) (Int.natCast_nonneg _)
      (mixed_cons h c r) t

lemma mixed_one (e m t : ℕ) : mixed e m [] 1 t = 1 := by
  simp [mixed, prefixSum, ways, fibre, apply_ite Finset.card]

/-- With no caps left, the fibre is the usual stars-and-bars count. -/
theorem mixed_free (e m : ℕ) : ∀ r t : ℕ,
    mixed e m [] (r+1) t = ((t+r).choose r : ℝ)
  | 0, t => by simp [mixed_one]
  | r+1, t =>
    have ih := mixed_free e m r
    show prefixSum (mixed e m [] (r+1)) t = _ from by
      simpa [prefixSum, ih, Nat.add_assoc] using
        congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.sum_range_add_choose t r)

end Prism
