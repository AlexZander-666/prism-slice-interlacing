import Prism.Prefix
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Polynomial

/-! Simultaneous extension of closed and interior counts after all caps have
    been eliminated. The integer parameter l can be nonpositive. -/

namespace Prism

lemma mixed_desc_nat (e m r t : ℕ) :
    (r.factorial : ℝ)⁻¹ * (descPochhammer ℝ r).eval ((t : ℝ) + r) =
      mixed e m [] (r+1) t := by
  rw [← Nat.cast_add, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mixed_free]

lemma mixed_desc (e m r : ℕ) (t : ℤ) (ht : -(r : ℤ) ≤ t) :
    (r.factorial : ℝ)⁻¹ * (descPochhammer ℝ r).eval ((t : ℝ) + r) =
      mixed e m [] (r+1) t :=
  if h : t < 0 then
    have hh : (t + r).toNat < r := by omega
    have hs : (((t + r).toNat : ℕ) : ℝ) = (t : ℝ) + r := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
    by rw [← hs, descPochhammer_eval_coe_nat_of_lt hh, mul_zero, mixed_causal _ _ _ _ _ h]
  else
    have he : 0 ≤ t := le_of_not_gt h
    have hs : (t.toNat : ℝ) = (t : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
    by simpa only [hs, Int.toNat_of_nonneg he] using mixed_desc_nat e m r t.toNat

/-- Polynomial of the total remaining after j upper shifts. -/
noncomputable def freeLift (r : ℕ) (l : ℤ) (j : ℕ) : ℝ[X] :=
  C (r.factorial : ℝ)⁻¹ * (ascPochhammer ℝ r).comp (C (l : ℝ) * X + C (1 - (j : ℝ)))

lemma freeLift_degree (r : ℕ) (l : ℤ) (j : ℕ) : (freeLift r l j).natDegree ≤ r :=
  have hd : (C (l : ℝ) * X + C (1 - (j : ℝ))).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le)
        ((natDegree_C _).le.trans (by decide)))
  (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
    ((Nat.mul_le_mul (ascPochhammer_natDegree ℝ r).le hd).trans (Nat.mul_one r).le))

lemma freeLift_closed (r m j : ℕ) {l : ℤ} (hl : 0 < l) (hj : j ≤ r) :
    (freeLift r l j).eval (m : ℝ) = mixed 0 m [] (r+1) (m*l-j) :=
  have hml : 0 ≤ (m : ℤ)*l := mul_nonneg (Int.natCast_nonneg _) hl.le
  have hz : -(r : ℤ) ≤ m*l-j := by omega
  have harg : (l : ℝ)*m + (1 - (j : ℝ)) = (((m : ℤ)*l-j : ℤ) : ℝ) + r - r + 1 := by
    push_cast
    ring
  by
    rw [freeLift, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C,
      harg, ← descPochhammer_eval_eq_ascPochhammer, mixed_desc 0 m r _ hz]

lemma freeLift_open (r m j : ℕ) {l : ℤ} (hl : 0 < l) (hm : 0 < m) :
    (freeLift r l j).eval (-(m : ℝ)) =
      (-1 : ℝ)^r * mixed 1 m [] (r+1) (m*l-↑(r+1 : ℕ)+j) :=
  have hml : 0 < (m : ℤ)*l := mul_pos (Int.natCast_pos.mpr hm) hl
  have hz : -(r : ℤ) ≤ m*l-↑(r+1 : ℕ)+j := by omega
  have harg : (l : ℝ) * (-(m : ℝ)) + (1 - j) =
      -((((m : ℤ)*l-↑(r+1 : ℕ)+j : ℤ) : ℝ) + r) := by
    push_cast
    ring
  by
    rw [freeLift, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C,
      harg, ascPochhammer_eval_neg_eq_descPochhammer, mul_left_comm,
      mixed_desc 1 m r _ hz]

/-- A polynomial extension for an intermediate state. The final hyperplane dimension
    n stays fixed. r caps have been removed and j upper shifts have been chosen. -/
structure Lift (n r j : ℕ) (l : ℤ) (c : List ℕ) (P : ℝ[X]) : Prop where
  degree : P.natDegree ≤ n
  closed : ∀ m : ℕ, P.eval (m : ℝ) = mixed 0 m c r (m*l-j)
  interior : ∀ m : ℕ, 0 < m →
    P.eval (-(m : ℝ)) = (-1 : ℝ)^n * mixed 1 m c r (m*l-r+j)

lemma lift_leaf {n j : ℕ} {l : ℤ} (hj : j ≤ n+1) (h : l+j ≤ n)
    (hs : l ≤ 0 → 0 < j) : ∃ P, Lift n (n+1) j l [] P :=
  if hl : 0 < l then
    ⟨freeLift n l j, freeLift_degree _ _ _, fun m ↦ freeLift_closed _ _ _ hl (by omega),
      fun m hm ↦ freeLift_open _ _ _ hl hm⟩
  else
    have hl' := le_of_not_gt hl
    have hj' := hs hl'
    ⟨0, natDegree_zero.le.trans (Nat.zero_le n),
      fun m ↦
        have hn := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hl'
        eval_zero.trans (mixed_causal _ _ _ _ _ (by omega)).symm,
      fun m hm ↦
        have hn : (m : ℤ) * l ≤ l :=
          (mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ m from Int.natCast_pos.mpr hm) hl').trans_eq
            (one_mul l)
        by rw [eval_zero, mixed_causal 1 m [] _ _ (by omega), mul_zero]⟩

variable {n r d j : ℕ} {l : ℤ} {c : List ℕ} {A B : ℝ[X]}

lemma lift_node_closed (ha : Lift n (r+1) j l c A)
    (hb : Lift n (r+1) (j+1) (l-d) c B) (m : ℕ) :
    (A-B).eval (m : ℝ) = mixed 0 m (d::c) r (m*l-j) := by
  rw [eval_sub, ha.closed, hb.closed, mixed_cons (by decide : 0 ≤ 1)]
  grind

lemma lift_node_open (hd : 0 < d) (ha : Lift n (r+1) j l c A)
    (hb : Lift n (r+1) (j+1) (l-d) c B) (m : ℕ) (hm : 0 < m) :
    (A-B).eval (-(m : ℝ)) = (-1 : ℝ)^n * mixed 1 m (d::c) r (m*l-r+j) := by
  rw [eval_sub, ha.interior m hm, hb.interior m hm, mixed_cons (le_refl 1),
    Nat.sub_add_cancel (Nat.mul_pos hm hd), mul_sub]
  grind

/-- Eliminate all upper bounds while preserving both evaluations of one
    polynomial. l+j ≤ n excludes a spurious zero-total term at the last leaf. -/
theorem lift_exists (n : ℕ) : ∀ (c : List ℕ) (r j : ℕ) (l : ℤ),
    (∀ d ∈ c, 0 < d) → r + c.length = n+1 → j ≤ r → l+j ≤ n →
    (l ≤ 0 → 0 < j) → ∃ P, Lift n r j l c P
  | [], r, j, l, _, hr, hj, h, hs =>
    have he : r = n+1 := hr
    he.symm ▸ lift_leaf (n := n) (j := j) (l := l) (hj.trans_eq he) h hs
  | d :: c, r, j, l, hc, hr, hj, h, hs =>
    have hd := hc d List.mem_cons_self
    have hc' : ∀ a ∈ c, 0 < a := fun a ha ↦ hc a (List.mem_cons_of_mem _ ha)
    have hr' : r+1+c.length = n+1 := by
      simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm r 1] using hr
    let ⟨A, ha⟩ := lift_exists n c (r+1) j l hc' hr' (Nat.le_succ_of_le hj) h hs
    let ⟨B, hb⟩ := lift_exists n c (r+1) (j+1) (l-d) hc' hr' (Nat.succ_le_succ hj)
      (by omega) (fun _ ↦ Nat.succ_pos _)
    ⟨A-B, (natDegree_sub_le _ _).trans (max_le ha.degree hb.degree),
      lift_node_closed ha hb, lift_node_open hd ha hb⟩

/-- Ehrhart polynomial extension and reciprocity on the original lattice counts.
    The bound k < length is enough here, in particular throughout n ≥ 2k. -/
theorem ehrhart_extension {k : ℕ} (hk : 0 < k) (hn : k < c.length)
    (hc : ∀ d ∈ c, 0 < d) :
    ∃ P : ℝ[X], P.natDegree < c.length ∧
      (∀ m : ℕ, P.eval (m : ℝ) = count 0 m k c) ∧
      ∀ m : ℕ, 0 < m → P.eval (-(m : ℝ)) =
        (-1 : ℝ)^(c.length-1) * count 1 m k c :=
  let ⟨P, h⟩ := lift_exists (c.length-1) c 0 0 k hc (by omega)
    (le_refl _) (by omega) (by omega)
  have hdeg := h.degree
  ⟨P, by omega,
    fun m ↦ by simpa only [Nat.cast_zero, sub_zero, mixed, count] using h.closed m,
    fun m hm ↦ by simpa only [Nat.cast_zero, sub_zero, add_zero, mixed, count]
      using h.interior m hm⟩

end Prism
