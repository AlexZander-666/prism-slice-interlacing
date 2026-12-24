import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

open Finset

/-! Exact lattice fibres. A zero lower margin gives the closed slice,
    while margin one gives its relative interior for positive dilations. -/
namespace Prism

/-- The discrete coordinate interval left by a margin at both boundary faces. -/
def box (e m d : ℕ) : Finset ℕ := Icc e (m * d - e)

lemma mem_box {e m d y : ℕ} :
    y ∈ box e m d ↔ e ≤ y ∧ y + e ≤ m * d := by
  simp only [box, mem_Icc]
  omega

/-- Prefixing the distinguished coordinate does not identify distinct tails. -/
def prepend : (Σ _ : ℕ, List ℕ) ↪ List ℕ :=
  ⟨fun a ↦ a.1 :: a.2, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩

/-- Enumerate the exact lattice points with prescribed total, without duplicates. -/
def fibre (e m : ℕ) : List ℕ → ℤ → Finset (List ℕ)
  | [], t => if t = 0 then {[]} else ∅
  | d :: c, t =>
    ((box e m d).sigma fun y ↦ fibre e m c (t - y)).map prepend

/-- Count the fibre by its actual cardinality. -/
def ways (e m : ℕ) (c : List ℕ) (t : ℤ) : ℕ := (fibre e m c t).card

/-- Count the m-th closed or interior dilation of a level-k slice. -/
def count (e m k : ℕ) (c : List ℕ) : ℕ := ways e m c ((m : ℤ) * k)

variable {e m k d : ℕ} {c c' : List ℕ} {t : ℤ}

lemma mem_cons_fibre {y : ℕ} {ys : List ℕ} :
    y :: ys ∈ fibre e m (d :: c) t ↔ y ∈ box e m d ∧ ys ∈ fibre e m c (t - y) :=
  (Finset.mem_map' prepend (a := ⟨y, ys⟩)).trans Finset.mem_sigma

lemma nil_not_mem_cons : [] ∉ fibre e m (d :: c) t :=
  fun h ↦ let ⟨_, _, h'⟩ := Finset.mem_map.mp h
          List.cons_ne_nil _ _ h'

/-- Link the computation to coordinate inequalities and the single hyperplane equation. -/
theorem mem_fibre (e m : ℕ) : ∀ (c ys : List ℕ) (t : ℤ),
    ys ∈ fibre e m c t ↔
      List.Forall₂ (fun y d ↦ e ≤ y ∧ y + e ≤ m*d) ys c ∧ (ys.sum : ℤ) = t
  | [], ys, t => by
      simp [fibre, List.forall₂_nil_right_iff, apply_ite (fun s : Finset (List ℕ) ↦ ys ∈ s)]
      grind
  | _ :: _, [], _ => iff_of_false nil_not_mem_cons (fun h ↦ List.cons_ne_nil _ _
      (List.forall₂_nil_left_iff.mp h.1))
  | d :: ds, y :: ys, t =>
      mem_cons_fibre.trans ((mem_box.and (mem_fibre e m ds ys (t-y))).trans
        (by simp only [List.forall₂_cons, List.sum_cons, Nat.cast_add,
          eq_sub_iff_add_eq', and_assoc]))

/-- The ordinary lattice condition, with equality at either face allowed. -/
lemma closed_points (ys : List ℕ) :
    ys ∈ fibre 0 m c ((m : ℤ)*k) ↔
      List.Forall₂ (fun y d ↦ y ≤ m*d) ys c ∧ ys.sum = m*k := by
  simp only [mem_fibre, Nat.zero_le, true_and, Nat.add_zero, ← Nat.cast_mul, Nat.cast_inj]

/-- Strict inequalities on every face for the interior. -/
lemma interior_points (ys : List ℕ) :
    ys ∈ fibre 1 m c ((m : ℤ)*k) ↔
      List.Forall₂ (fun y d ↦ 0 < y ∧ y < m*d) ys c ∧ ys.sum = m*k := by
  simp only [mem_fibre, ← Nat.cast_mul, Nat.cast_inj, Nat.lt_iff_add_one_le, Nat.zero_add]

/-- Count by the first coordinate, with an integer residual sum. -/
lemma ways_cons :
    ways e m (d :: c) t = ∑ y ∈ box e m d, ways e m c (t-y) :=
  (card_map (f := prepend)).trans (card_sigma _ _)

/-- The order of two consecutive capacity bounds does not affect the count. -/
lemma ways_swap (e m a b : ℕ) (c : List ℕ) (t : ℤ) :
    ways e m (a :: b :: c) t = ways e m (b :: a :: c) t := by
  simp only [ways_cons]
  exact sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    congrArg (ways e m c) (sub_right_comm _ _ _))

/-- Permute the marked coordinate to the front, retaining its original value. -/
theorem ways_perm (e m : ℕ) (h : c.Perm c') :
    ∀ t, ways e m c t = ways e m c' t :=
  List.Perm.recOn (motive := fun l l' _ ↦ ∀ s, ways e m l s = ways e m l' s) h
    (fun _ ↦ rfl)
    (fun _ {_ _} _ ih _ ↦ ways_cons.trans ((sum_congr rfl fun _ _ ↦ ih _).trans ways_cons.symm))
    (fun _ _ _ _ ↦ ways_swap _ _ _ _ _ _)
    (fun _ _ ih ih' s ↦ (ih s).trans (ih' s))

lemma count_perm (h : c.Perm c') : count e m k c = count e m k c' :=
  ways_perm _ _ h _

/-- Possible values of the unit coordinate, conditional on parent value y. -/
def parts (e m d y : ℕ) : Finset ℕ :=
  Icc (max e (y + e - m*d)) (min (m-e) (y-e))

lemma mem_parts {y z : ℕ} (hy : e ≤ y) :
    z ∈ parts e m d y ↔ z ∈ box e m 1 ∧ z ≤ y ∧ y-z ∈ box e m d := by
  simp only [parts, mem_Icc, mem_box, Nat.mul_one]
  omega

/-- Exact split weight for both closed points and interior points. -/
lemma card_parts {y : ℕ} (hh : e ≤ 1) (hd : 0 < d) (hy : y ∈ box e m (d+1)) :
    #(parts e m d y) = 1-e + min (y-e) (min (m-e) (m*(d+1)-e-y)) :=
  have hm : m ≤ m*d := Nat.le_mul_of_pos_right _ hd
  have hlo := (mem_box.mp hy).1
  have hhi := (mem_box.mp hy).2
  by
    simp only [parts, Nat.card_Icc, Nat.mul_succ] at *
    omega

lemma add_mem_box {z w : ℕ} (hz : z ∈ box e m 1) (hw : w ∈ box e m d) :
    z + w ∈ box e m (d+1) := by
  simp only [mem_box, Nat.mul_zero, Nat.mul_succ] at *
  omega

/-- Sum over split values by grouping them by the original value. -/
theorem regroup (e m d : ℕ) (f : ℕ → ℕ) :
    (∑ z ∈ box e m 1, ∑ w ∈ box e m d, f (z+w)) =
    ∑ y ∈ box e m (d+1), #(parts e m d y) * f y := by
  refine (sum_sigma (box e m 1) (fun _ ↦ box e m d)
    (fun a : Σ _ : ℕ, ℕ ↦ f (a.1 + a.2))).symm.trans ?_
  refine Eq.trans ?_ ((sum_sigma (box e m (d+1)) (parts e m d)
    (fun a : Σ _ : ℕ, ℕ ↦ f a.1)).trans
      (sum_congr rfl fun y _ ↦ (sum_const (f y)).trans (Nat.nsmul_eq_mul _ _)))
  exact sum_bij' (fun a _ ↦ ⟨a.1+a.2, a.1⟩) (fun b _ ↦ ⟨b.2, b.1-b.2⟩)
    (fun a ha ↦
      have h := mem_sigma.mp ha
      have hy := add_mem_box h.1 h.2
      mem_sigma.mpr ⟨hy, (mem_parts (mem_box.mp hy).1).mpr
        ⟨h.1, Nat.le_add_right _ _, (Nat.add_sub_cancel_left _ _).symm ▸ h.2⟩⟩)
    (fun _ hb ↦
      have h := mem_sigma.mp hb
      have hp := (mem_parts (mem_box.mp h.1).1).mp h.2
      mem_sigma.mpr ⟨hp.1, hp.2.2⟩)
    (fun _ _ ↦ Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left _ _)))
    (fun _ hb ↦
      have h := mem_sigma.mp hb
      have hp := (mem_parts (mem_box.mp h.1).1).mp h.2
      Sigma.ext (Nat.add_sub_of_le hp.2.1) HEq.rfl)
    (fun _ _ ↦ rfl)

/-- The marked generating coefficient, including the zero-weight boundary case. -/
theorem ways_split (hh : e ≤ 1) (hd : 0 < d) (m : ℕ) (c : List ℕ) (t : ℤ) :
    ways e m (1 :: d :: c) t =
    ∑ y ∈ box e m (d+1),
      (1-e + min (y-e) (min (m-e) (m*(d+1)-e-y))) * ways e m c (t-y) := by
  simpa only [ways_cons, sub_sub, Nat.cast_add] using
    (regroup e m d (fun y ↦ ways e m c (t-y))).trans
      (sum_congr rfl fun _ hy ↦ congrArg (· * ways e m c (t-_)) (card_parts hh hd hy))

/-- Exact change at an arbitrary marked position after a common permutation. -/
theorem count_split {v w : List ℕ} (hh : e ≤ 1) (hd : 0 < d)
    (hv : v.Perm ((d+1) :: c)) (hw : w.Perm (1 :: d :: c)) :
    count e m k v = (∑ y ∈ box e m (d+1), ways e m c ((m : ℤ) * k - y)) ∧
    count e m k w = (∑ y ∈ box e m (d+1),
      (1-e + min (y-e) (min (m-e) (m*(d+1)-e-y))) * ways e m c ((m : ℤ) * k - y)) :=
  ⟨(count_perm hv).trans ways_cons, (count_perm hw).trans (ways_split hh hd _ _ _)⟩

end Prism
