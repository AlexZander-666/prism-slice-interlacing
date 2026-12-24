import Prism.Degree
import Prism.Roots
import Prism.Phase

open Polynomial

/-! Original problem, exact bridge to polynomial signs, and threshold quantifiers. -/
namespace Prism

/-- A marked split, allowing arbitrary coordinate permutations in either row.
    Here d denotes the residual bound, so the original bound was d+1. -/
structure Instance (k : ℕ) (v w : List ℕ) : Prop where
  level : 2 ≤ k
  positive : ∀ a ∈ v, 0 < a
  total : k < v.sum
  mark : ∃ (d : ℕ) (c : List ℕ), 0 < d ∧
    v.Perm ((d+1) :: c) ∧ w.Perm (1 :: d :: c)

variable {k d : ℕ} {v w : List ℕ}

/-- Every individual position in an ordered vector is covered by the definition. -/
lemma ordered_split (a b : List ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hp : ∀ u ∈ a ++ d :: b, 0 < u) (hs : k < (a ++ d :: b).sum) :
    Instance k (a ++ d :: b) (a ++ (d-1) :: 1 :: b) :=
  ⟨hk, hp, hs, d-1, a++b, by omega,
    by simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using
      (List.perm_middle (l₁ := a) (l₂ := b) (a := d)),
    List.perm_middle.trans (((List.perm_middle).cons (d-1)).trans (List.Perm.swap _ _ _))⟩

lemma Instance.length (h : Instance k v w) : w.length = v.length+1 :=
  let ⟨_, _, _, hv, hw⟩ := h.mark
  hw.length_eq.trans (congrArg (· + 1) hv.length_eq.symm)

lemma Instance.child_positive (h : Instance k v w) : ∀ a ∈ w, 0 < a :=
  let ⟨_, _, hd, hv, hw⟩ := h.mark
  fun a ha ↦
    (List.mem_cons.mp (hw.mem_iff.mp ha)).elim (fun he ↦ he.symm ▸ Nat.one_pos)
      fun ha' ↦ (List.mem_cons.mp ha').elim (fun he ↦ he.symm ▸ hd)
        fun ha'' ↦ h.positive a (hv.mem_iff.mpr (List.mem_cons_of_mem _ ha''))

lemma Instance.child_total (h : Instance k v w) : w.sum = v.sum :=
  let ⟨_, _, _, hv, hw⟩ := h.mark
  hw.sum_eq.trans ((by simp only [List.sum_cons, Nat.add_comm, Nat.add_assoc,
    Nat.add_left_comm] : _ = _).trans hv.sum_eq.symm)

/-- The dimension variable is always the number of parent coordinates. -/
def deg (k : ℕ) (v : List ℕ) : ℕ := v.length - v.length ⌈/⌉ k

lemma Instance.deg_child (h : Instance k v w) (hn : 2*k ≤ v.length) :
    deg k w = deg k v + if k ∣ v.length then 0 else 1 := by
  simpa only [deg, h.length] using exact_degree_step h.level hn

/-- All the actual root evaluations needed from the analytic steps E, B and F. -/
def SignList (k : ℕ) (v w : List ℕ) : Prop :=
  ∃ p : ℕ → ℝ, p 0 = 0 ∧ StrictAntiOn p (Set.Iic (deg k v)) ∧
    ∀ j, 0 < j → j ≤ deg k v →
      (numerator k v).eval (p j) = 0 ∧ 0 < (-1 : ℝ)^j * (numerator k w).eval (p j)

/-- Deduce strict interlacing of the original normalized slice numerators
    from the complete sign witness, including the equal-degree branch. -/
theorem marked_interlaces (h : Instance k v w) (hn : 2*k ≤ v.length)
    (hs : SignList k v w) : ChildFirst (numerator k v) (numerator k w) :=
  have hp := normalized h.level hn h.positive
  have hq := normalized h.level (hn.trans ((Nat.le_succ _).trans_eq h.length.symm))
    h.child_positive
  let ⟨p, h0, ha, hw⟩ := hs
  have hr := row_of_zeros (leadingCoeff_ne_zero.mp hp.leading.ne') hp.degree h0 ha
    (fun j hj hb ↦ (hw j hj hb).1)
  have ht := h.deg_child hn
  have hsg : ∀ j ≤ deg k v, 0 < (-1 : ℝ)^j * (numerator k w).eval (p j)
    | 0, _ => by simp [h0, hq.constant]
    | j+1, hj => (hw _ (Nat.succ_pos j) hj).2
  childFirst_of_signs hr hq.leading (show (numerator k w).natDegree = deg k w from hq.degree)
    (show deg k v ≤ deg k w by omega) (show deg k w ≤ deg k v + 1 by grind) hsg

/-- An estimate at a fixed level, stated uniformly over all capacities and marks. -/
def Covers (k B : ℕ) : Prop :=
  ∀ v w : List ℕ, Instance k v w → B*k ≤ v.length → SignList k v w

/-- The original universal assertion in its stronger strict form. -/
def UniformStrict : Prop :=
  ∃ B : ℕ, 2 ≤ B ∧ ∀ (k : ℕ) (v w : List ℕ), Instance k v w →
    B*k ≤ v.length → ChildFirst (numerator k v) (numerator k w)

theorem uniform_of_covers (B : ℕ) (hb : 2 ≤ B) (h : ∀ k, 2 ≤ k → Covers k B) :
    UniformStrict :=
  ⟨B, hb, fun k v w hvw hn ↦ marked_interlaces hvw
    ((Nat.mul_le_mul_right k hb).trans hn) (h k hvw.level v w hvw hn)⟩

/-- Merge the large-layer bound with separate fixed-layer bounds by one finite
    maximum. Neither the requested dimension nor the capacities enter that maximum. -/
theorem uniform_from_two_ranges (K X : ℕ) (hbig : ∀ k, K ≤ k → Covers k X)
    (hsmall : ∀ k, 2 ≤ k → k < K → ∃ B, Covers k B) :
    UniformStrict :=
  let Y : ℕ → ℕ := fun k ↦
    if h : 2 ≤ k ∧ k < K then Classical.choose (hsmall k h.1 h.2) else 0
  let B := max (max 2 X) ((Finset.range K).sup Y)
  have hb : 2 ≤ B := (le_max_left _ X).trans (le_max_left _ _)
  have hx : X ≤ B := (le_max_right 2 _).trans (le_max_left _ _)
  uniform_of_covers B hb fun k hk v w h hn ↦
    if he : K ≤ k then
      hbig k he v w h ((Nat.mul_le_mul_right k hx).trans hn)
    else
      have hy : 2 ≤ k ∧ k < K := ⟨hk, lt_of_not_ge he⟩
      have ht : Y k ≤ B :=
        (Finset.le_sup (f := Y) (Finset.mem_range.mpr hy.2)).trans (le_max_right _ _)
      have hc : Covers k (Y k) := by
        simpa only [Y, dif_pos hy] using Classical.choose_spec (hsmall k hy.1 hy.2)
      hc v w h ((Nat.mul_le_mul_right k ht).trans hn)

end Prism
