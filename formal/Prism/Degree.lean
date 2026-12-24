import Prism.Difference
import Mathlib.Algebra.Order.Floor.Div

open Polynomial Finset

/-! Determine the codegree and the leading coefficient by counting the first
    interior fibre. Establish the exact numerator equality in formal power series. -/
namespace Prism

variable {k n m : ℕ} {c : List ℕ}

lemma length_le_open_total {ys : List ℕ}
    (h : List.Forall₂ (fun y d ↦ 0 < y ∧ y < m*d) ys c) :
    c.length ≤ ys.sum := by
  induction h
  all_goals grind

/-- Each capacity is at least one, so the interval 1,...,m-1 suffices. -/
lemma fill_open (hm : 2 ≤ m) : ∀ (c : List ℕ) (t : ℕ),
    (∀ d ∈ c, 0 < d) → c.length ≤ t → t ≤ c.length*(m-1) →
    ∃ ys, List.Forall₂ (fun y d ↦ 0 < y ∧ y < m*d) ys c ∧ ys.sum = t
  | [], t, _, _, hb => ⟨[], .nil, by simpa [eq_comm] using hb⟩
  | d :: c, t, hc, ha, hb =>
    have hd := hc d List.mem_cons_self
    have ht : c.length+1 ≤ t := ha
    have hb' : t ≤ c.length*(m-1) + (m-1) := by
      simpa only [List.length_cons, Nat.succ_mul] using hb
    have hcmin := Nat.le_mul_of_pos_right c.length (show 0 < m-1 by omega)
    let y := min (m-1) (t-c.length)
    have hy : 0 < y ∧ y < m*d :=
      have hmd := Nat.le_mul_of_pos_right m hd
      by omega
    let ⟨ys, hp, he⟩ := fill_open hm c (t-y) (fun _ h ↦ hc _ (List.mem_cons_of_mem _ h))
      (by omega) (by omega)
    ⟨y :: ys, .cons hy hp, by rw [List.sum_cons, he, Nat.add_sub_of_le (by omega)]⟩

lemma no_interior (h : m*k < c.length) : count 1 m k c = 0 :=
  card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun ys hy ↦
    have hp := (interior_points ys).mp hy
    (not_le.mpr h) ((length_le_open_total hp.1).trans_eq hp.2))

lemma has_interior (hn : 2*k ≤ c.length) (hc : ∀ d ∈ c, 0 < d)
    (hm : 2 ≤ m) (ht : c.length ≤ m*k) : 0 < count 1 m k c :=
  have hmul := Nat.mul_le_mul_right (m-1) hn
  have hmk := Nat.mul_le_mul_right k (show m ≤ 2*(m-1) by omega)
  have hle : m*k ≤ c.length*(m-1) :=
    hmk.trans ((show 2*(m-1)*k = 2*k*(m-1) from mul_right_comm _ _ _).le.trans hmul)
  let ⟨ys, hx, hs⟩ := fill_open hm c (m*k) hc ht hle
  card_pos.mpr ⟨ys, (interior_points ys).mpr ⟨hx, hs⟩⟩

lemma count_zero (k : ℕ) : ∀ c : List ℕ, count 0 0 k c = 1
  | [] => by simp [count, ways, fibre]
  | d :: c => by
    simpa [count, ways_cons, box] using count_zero k c

lemma codegree_bounds (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    2 ≤ n ⌈/⌉ k ∧ n ⌈/⌉ k ≤ n ∧ n ≤ (n ⌈/⌉ k) * k :=
  have hk' : 0 < k := by omega
  have ht : n ≤ k * (n ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk').mp le_rfl
  have hh : ¬ n ⌈/⌉ k ≤ 1 := fun h ↦ by
    have := (ceilDiv_le_iff_le_mul hk').mp h
    omega
  ⟨by omega, (ceilDiv_le_iff_le_mul hk').mpr (Nat.le_mul_of_pos_left _ hk'),
    ht.trans_eq (mul_comm _ _)⟩

lemma open_below (hk : 0 < k) (c : List ℕ) (t : ℤ) (ht : t < ↑(c.length ⌈/⌉ k)) :
    openSeq k c t = 0 :=
  if h : 0 < t then
    have hh : ¬ c.length ⌈/⌉ k ≤ t.toNat := by omega
    have hx : t.toNat*k < c.length :=
      (mul_comm _ _).trans_lt (lt_of_not_ge (mt (ceilDiv_le_iff_le_mul hk).mpr hh))
    by rw [openSeq, if_pos h, no_interior hx, Nat.cast_zero]
  else if_neg h

noncomputable section

/-- The closed-slice numerator. The defining series identity is proved below. -/
def numerator (k : ℕ) (c : List ℕ) : ℝ[X] := num c.length (closedSeq k c)

/-- All required normalizations, including the actual degree and positivity
    at each end of the coefficient list. -/
structure Normalized (k : ℕ) (c : List ℕ) : Prop where
  series : (numerator k c : PowerSeries ℝ) = (1-PowerSeries.X)^c.length *
    PowerSeries.mk fun m ↦ (count 0 m k c : ℝ)
  degree : (numerator k c).natDegree = c.length - c.length ⌈/⌉ k
  leading : 0 < (numerator k c).leadingCoeff
  constant : (numerator k c).eval 0 = 1

theorem normalized (hk : 2 ≤ k) (hn : 2*k ≤ c.length) (hc : ∀ d ∈ c, 0 < d) :
    Normalized k c :=
  have hk' : 0 < k := by omega
  have hnk : k < c.length := by omega
  have ⟨hm, ha, ht⟩ := codegree_bounds hk hn
  have hpos : 0 < openSeq k c (↑(c.length ⌈/⌉ k : ℕ) : ℤ) := by
    simpa [openSeq, show 0 < c.length ⌈/⌉ k by omega] using has_interior hn hc hm ht
  let ⟨hs, hd, hl, h0⟩ := dual_degree (by omega) ha (closed_causal k c)
    (numerator_dual hk' hnk hc) (open_below hk' c) hpos
  ⟨by simpa [numerator, gen, closedSeq] using hs,
    hd, hpos.trans_eq hl.symm,
    h0.trans (by simp [closedSeq, count_zero])⟩

/-- Exact reciprocal coefficient, including all boundary indices. -/
theorem coeff_interior (hk : 0 < k) (hn : k < c.length) (hc : ∀ d ∈ c, 0 < d)
    (j : ℕ) : (numerator k c).coeff j = back c.length (openSeq k c) (c.length-(j : ℤ)) :=
  have hz : ∀ t : ℤ, c.length ≤ t → back c.length (closedSeq k c) t = 0 :=
    fun t ht ↦ (numerator_dual hk hn hc t).trans
      (back_below (a := 1) (f := openSeq k c)
        (fun i hi ↦ if_neg (by omega : ¬ 0 < i)) c.length _ (by omega))
  (coeff_num (closed_causal k c) hz j).trans (numerator_dual hk hn hc j)

lemma codegree_step (hk : 0 < k) (n : ℕ) :
    (n+1) ⌈/⌉ k = n ⌈/⌉ k + (if k ∣ n then 1 else 0) :=
  have ht : n ≤ k * (n ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hs : (n+1) ⌈/⌉ k ≤ n ⌈/⌉ k + 1 :=
    (ceilDiv_le_iff_le_mul hk).mpr (by rw [Nat.mul_succ]; omega)
  have hl : n ⌈/⌉ k ≤ (n+1) ⌈/⌉ k := (gc_mul_ceilDiv hk).monotone_l (Nat.le_succ _)
  if h : k ∣ n then
    let ⟨q, hq⟩ := h
    have hle : n ⌈/⌉ k ≤ q := (ceilDiv_le_iff_le_mul hk).mpr hq.le
    have hn : ¬ (n+1) ⌈/⌉ k ≤ q := fun hh ↦
      (Nat.not_succ_le_self n) (((ceilDiv_le_iff_le_mul hk).mp hh).trans_eq hq.symm)
    by simp only [if_pos h, le_antisymm hs (lt_of_le_of_lt hle (lt_of_not_ge hn))]
  else
    have hx : n ≠ k * (n ⌈/⌉ k) := fun he ↦ h ⟨_, he⟩
    have he := le_antisymm ((ceilDiv_le_iff_le_mul hk).mpr (ht.lt_of_ne hx)) hl
    by simpa only [if_neg h, Nat.add_zero] using he

lemma exact_degree_step (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    (n+1) - (n+1) ⌈/⌉ k = n - n ⌈/⌉ k + if k ∣ n then 0 else 1 :=
  have ha := (codegree_bounds hk hn).2.1
  have hb := codegree_step (k := k) (by omega) n
  by grind

end
end Prism
