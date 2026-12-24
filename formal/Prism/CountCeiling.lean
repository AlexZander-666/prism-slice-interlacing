import Prism.Marked

open Finset

/-! Exact upper bounds for constrained and marked fibres. -/
namespace Prism

variable {e m n k d : ℕ} {v w c : List ℕ} {t : ℤ}

lemma mixed_nonneg (e m : ℕ) (c : List ℕ) : ∀ r t, 0 ≤ mixed e m c r t
  | 0, _ => Nat.cast_nonneg _
  | r+1, _ => by
    rw [mixed, prefixSum]
    exact sum_nonneg fun _ _ ↦ mixed_nonneg _ _ _ r _

lemma mixed_upper (he : e ≤ 1) (m : ℕ) :
    ∀ (c : List ℕ) (r : ℕ) (t : ℤ),
      mixed e m c r t ≤ mixed e m [] (r+c.length) (t-↑(e*c.length : ℕ))
  | [], _, _ => by simp only [List.length_nil, Nat.mul_zero, Nat.cast_zero, sub_zero, Nat.add_zero, le_refl]
  | d::c, r, t =>
    have h := (mixed_cons he c r t (d := d) (m := m)).trans_le
      (sub_le_self _ (mixed_nonneg _ _ _ _ _))
    by
      rw [List.length_cons, Nat.mul_succ, Nat.cast_add, add_comm (↑(e*c.length) : ℤ),
        ← sub_sub, show r+(c.length+1) = r+1+c.length by omega]
      exact h.trans (mixed_upper he m c _ _)

lemma weighted_prefix {f : ℤ → ℝ} (hf : Causal f) (t : ℤ) :
    ∀ n : ℕ, ∑ i ∈ range n, ((i:ℝ)+1) * f (t-i) =
      prefixSum (prefixSum f) t - prefixSum (prefixSum f) (t-n) - n*prefixSum f (t-n)
  | 0 => by simp
  | n+1 => by
    rw [sum_range_succ, weighted_prefix hf, Nat.cast_succ, Nat.cast_succ, ← sub_sub]
    linarith only [prefix_step (prefix_causal f) (t-n), prefix_step hf (t-n),
      congrArg ((n:ℝ) * ·) (prefix_step hf (t-n))]


def extra (e m d : ℕ) (c : List ℕ) (t : ℤ) : ℕ :=
  ∑ y ∈ box e m (d+1),
    min (y-e) (min (m-e) (m*(d+1)-e-y)) * ways e m c (t-y)

lemma extra_id (he : e ≤ 1) (hd : 0 < d) (m : ℕ) (c : List ℕ) (t : ℤ) :
    ways e m (1::d::c) t = (1-e)*ways e m ((d+1)::c) t + extra e m d c t := by
  rw [ways_split he hd, ways_cons, extra, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ add_mul _ _ _

lemma weighted_mixed (e m n : ℕ) (c : List ℕ) (t : ℤ) :
    (∑ y ∈ range n, (y:ℝ)*mixed e m c 0 (t-y)) ≤ mixed e m c 2 (t-1) :=
  match n with
  | 0 => by rw [sum_range_zero]; exact mixed_nonneg _ _ _ _ _
  | n+1 =>
    have hh := weighted_prefix (mixed_causal e m c 0) (t-1) n
    have hu : (∑ i ∈ range n, ((i:ℝ)+1) * mixed e m c 0 (t-1-i)) ≤ mixed e m c 2 (t-1) :=
      hh.trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
        (mixed_nonneg e m c 1 _)) |>.trans (sub_le_self _ (mixed_nonneg e m c 2 _)))
    by
      rw [sum_range_succ']
      simpa only [Nat.cast_succ, Nat.cast_zero, zero_mul, add_zero,
        ← sub_sub, sub_right_comm t 1] using hu


lemma extra_le_mixed (e m d : ℕ) (c : List ℕ) (t : ℤ) :
    (extra e m d c t : ℝ) ≤ mixed e m c 2 (t-e-1) :=
  have hle : extra e m d c t ≤
      ∑ y ∈ box e m (d+1), (y-e) * ways e m c (t-y) :=
    sum_le_sum fun _ _ ↦ Nat.mul_le_mul_right _ (min_le_left _ _)
  have hr := weighted_mixed e m (m*(d+1)-e+1-e) c (t-e)
  (Nat.cast_le.mpr hle).trans (by
    rw [box, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simpa only [Nat.add_sub_cancel_left, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, ← sub_sub,
      mixed] using hr)

lemma extra_upper (he : e ≤ 1) (m d : ℕ) (c : List ℕ) (t : ℤ) :
    (extra e m d c t : ℝ) ≤
      mixed e m [] (2+c.length) (t-↑(e*(c.length+1) : ℕ)-1) :=
  have ht := (extra_le_mixed e m d c t).trans (mixed_upper he m c _ _)
  by simpa only [Nat.mul_succ, Nat.cast_add, ← sub_sub, sub_right_comm t,
    sub_right_comm (t - (e:ℤ))] using ht


def uncapped (n T : ℕ) := (T+(n-1)).choose T

lemma mixed_uncapped (hn : 0 < n) (e m T : ℕ) :
    mixed e m [] n T = (uncapped n T : ℝ) :=
  have h := mixed_free e m (n-1) T
  by simpa only [Nat.sub_add_cancel hn, uncapped, Nat.choose_symm_add (a := T)] using h

lemma ways_upper (he : e ≤ 1) (hn : 0 < c.length) (m T : ℕ)
    (ht : t-↑(e*c.length : ℕ) = T) :
    (ways e m c t : ℝ) ≤ (uncapped c.length T : ℝ) :=
  have hu := mixed_upper he m c 0 t
  by simpa only [ht, Nat.zero_add, mixed_uncapped hn, mixed] using hu

lemma marked_choose {T : ℕ} (hn : 0 < n) :
    n * (uncapped (n+1) T) = (T+1)*uncapped n (T+1) :=
  have hs := Nat.choose_succ_right_eq (T+n) T
  have hh : T+1+(n-1) = T+n := by omega
  by
    rw [uncapped, uncapped, Nat.add_sub_cancel, hh, mul_comm n, mul_comm (T+1), hs]
    simp only [Nat.add_sub_cancel_left]


lemma marked_upper (he : e ≤ 1) (m d : ℕ) (c : List ℕ)
    (hn : n = c.length+1) (T : ℕ) (ht : t-↑(e*n : ℕ) = T) :
    n * extra e m d c t ≤ T * uncapped n T :=
  have hn' : 0 < n := by omega
  have hu : (extra e m d c t : ℝ) ≤ mixed e m [] (n+1) (↑T-1) :=
    by simpa only [show 2+c.length = n+1 by omega, ← hn, ht] using extra_upper he m d c t
  match T with
  | 0 =>
    have hz : (extra e m d c t : ℝ) ≤ 0 := hu.trans_eq
      (mixed_causal _ _ _ _ _ (by simp))
    have hr : extra e m d c t = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hz)
    by rw [hr, Nat.mul_zero, Nat.zero_mul]
  | T+1 =>
    have hle : extra e m d c t ≤ uncapped (n+1) T :=
      Nat.cast_le (α := ℝ) |>.mp (by
        simpa only [Nat.cast_succ, add_sub_cancel_right, mixed_uncapped (Nat.succ_pos n)] using hu)
    (Nat.mul_le_mul_left n hle).trans_eq (marked_choose hn')

end Prism

