import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

open Polynomial Filter

/-! Root accounting for the same-parent sign criterion of the split problem. -/

noncomputable section
namespace Prism

/-- The index zero is a sentinel at the origin. All other indices enumerate the
    actual roots, including multiplicities, in decreasing order. -/
structure NegativeRow (P : ℝ[X]) (d : ℕ) (p : ℕ → ℝ) : Prop where
  nonzero : P ≠ 0
  degree : P.natDegree = d
  split : P.Splits
  zero : p 0 = 0
  anti : StrictAntiOn p (Set.Iic d)
  roots : P.roots = ((Finset.Ioc 0 d).image p).val

/-- Strict alternation starting with the child on the side of zero. -/
def ChildFirst (P Q : ℝ[X]) : Prop :=
  ∃ (d e : ℕ) (p q : ℕ → ℝ), NegativeRow P d p ∧ NegativeRow Q e q ∧
    d ≤ e ∧ e ≤ d+1 ∧ (∀ j < e, q (j+1) < p j) ∧ (∀ j < d, p (j+1) < q (j+1))

variable {P Q : ℝ[X]} {d e : ℕ} {p q : ℕ → ℝ}

/-- Distinct indexed roots already attain the degree bound. -/
lemma image_card (ha : StrictAntiOn p (Set.Iic d)) :
    ((Finset.Ioc 0 d).image p).card = d :=
  (Finset.card_image_of_injOn (ha.injOn.mono fun _ hj ↦ (Finset.mem_Ioc.mp hj).2)).trans
    ((Nat.card_Ioc 0 d).trans (Nat.sub_zero d))

/-- Degree saturation rules out an unlisted root or an extra copy. -/
lemma exhaust (hp : P ≠ 0) (hd : P.natDegree ≤ d) (ha : StrictAntiOn p (Set.Iic d))
    (he : ∀ j, 0 < j → j ≤ d → P.eval (p j) = 0) :
    P.roots = ((Finset.Ioc 0 d).image p).val :=
  (Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun _ hx ↦
      let ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
      hjx ▸ (mem_roots hp).mpr (he j (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2))
    ((P.card_roots'.trans hd).trans_eq (image_card ha).symm)).symm

/-- A list of the right length with the verified pointwise evaluations yields a row. -/
lemma row_of_zeros (hp : P ≠ 0) (hd : P.natDegree = d) (h0 : p 0 = 0)
    (ha : StrictAntiOn p (Set.Iic d))
    (he : ∀ j, 0 < j → j ≤ d → P.eval (p j) = 0) :
    NegativeRow P d p :=
  let hr := exhaust hp hd.le ha he
  ⟨hp, hd, splits_iff_card_roots.mpr
    ((congrArg Multiset.card hr).trans ((image_card ha).trans hd.symm)), h0, ha, hr⟩

/-- All members of the root multiset lie to the left of zero. -/
lemma NegativeRow.negative (h : NegativeRow P d p) {x : ℝ} (hx : x ∈ P.roots) : x < 0 :=
  have hxv : x ∈ ((Finset.Ioc 0 d).image p).val := h.roots ▸ hx
  have hxi : x ∈ (Finset.Ioc 0 d).image p := hxv
  let ⟨_, hj, hjx⟩ := Finset.mem_image.mp hxi
  hjx ▸ (h.anti (Set.mem_Iic.mpr (Nat.zero_le d)) (Finset.mem_Ioc.mp hj).2
    (Finset.mem_Ioc.mp hj).1).trans_eq h.zero

/-- No root occurs twice. -/
lemma NegativeRow.simple (h : NegativeRow P d p) : P.roots.Nodup :=
  h.roots.symm ▸ (Finset.nodup _)

/-- To the far left the sign is determined by the degree and the leading term. -/
lemma far_sign (hq : 0 < Q.leadingCoeff) :
    ∀ᶠ x in atBot, 0 < (-1 : ℝ) ^ Q.natDegree * Q.eval x :=
  ((Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ (-1 : ℝ) ^ Q.natDegree)).mul
      Q.isEquivalent_atBot_lead).eventually_pos <|
    (eventually_lt_atBot (0 : ℝ)).mono fun x hx ↦ by
      simpa only [Pi.mul_apply, mul_left_comm ((-1 : ℝ) ^ Q.natDegree), ← mul_pow,
        neg_one_mul]
        using mul_pos hq (pow_pos (neg_pos.mpr hx) Q.natDegree)

/-- Consecutive signed tests force a genuine root in the open interval. -/
lemma gap_zero {a b : ℝ} {j : ℕ} (hab : a < b)
    (ha : 0 < (-1 : ℝ) ^ (j+1) * Q.eval a)
    (hb : 0 < (-1 : ℝ) ^ j * Q.eval b) :
    ∃ t ∈ Set.Ioo a b, Q.eval t = 0 :=
  have hl : (-1 : ℝ) ^ j * Q.eval a < 0 := by
    simpa only [pow_succ, mul_neg_one, neg_mul, neg_pos] using ha
  let ⟨t, ht, hz⟩ := intermediate_value_Ioo hab.le
    ((continuous_const.mul Q.continuous).continuousOn) (Set.mem_Ioo.mpr ⟨hl, hb⟩)
  ⟨t, ht, (mul_eq_zero.mp hz).resolve_left (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))⟩

/-- In the equal-degree case every gap is internal. In the other case the last
    witness is selected by the sign at negative infinity. -/
lemma child_witness (hq : 0 < Q.leadingCoeff) (hdeg : Q.natDegree = e) (he : e ≤ d+1)
    (ha : StrictAntiOn p (Set.Iic d)) (hs : ∀ j ≤ d, 0 < (-1 : ℝ)^j * Q.eval (p j))
    (j : ℕ) (hj : j < e) :
    ∃ t, Q.eval t = 0 ∧ t < p j ∧ (j < d → p (j+1) < t) :=
  have hjd : j ≤ d := Nat.le_of_lt_succ (hj.trans_le he)
  if h : j < d then
    let ⟨t, ht, hz⟩ := gap_zero (ha hjd (Nat.succ_le_of_lt h) (Nat.lt_succ_self j))
      (hs (j+1) (Nat.succ_le_of_lt h)) (hs j hjd)
    ⟨t, hz, ht.2, fun _ ↦ ht.1⟩
  else
    have hj' : d ≤ j := le_of_not_gt h
    have hjq : Q.natDegree = j+1 :=
      hdeg.trans (le_antisymm (he.trans (Nat.succ_le_succ hj')) (Nat.succ_le_of_lt hj))
    let ⟨a, hfar, hlt⟩ := ((far_sign hq).and (eventually_lt_atBot (p j))).exists
    have hh : 0 < (-1 : ℝ)^(j+1) * Q.eval a := hjq ▸ hfar
    let ⟨t, ht, hz⟩ := gap_zero hlt hh (hs j hjd)
    ⟨t, hz, ht.2, fun h' ↦ (h h').elim⟩

/-- Between successive parent values there is room for the correctly indexed
    child. The zero sentinel permits a uniform statement about the first gap. -/
lemma choose_child (hw : ∀ j < e, ∃ t, Q.eval t = 0 ∧ t < p j ∧ (j < d → p (j+1) < t)) :
    ∃ q : ℕ → ℝ, q 0 = 0 ∧
      ∀ j < e, Q.eval (q (j+1)) = 0 ∧ q (j+1) < p j ∧ (j < d → p (j+1) < q (j+1)) :=
  let w : ℕ → ℝ := fun j ↦ if h : j < e then Classical.choose (hw j h) else 0
  ⟨Nat.rec 0 (fun j _ ↦ w j), rfl, fun j hj ↦ by
    simpa only [Nat.rec, w, dif_pos hj] using Classical.choose_spec (hw j hj)⟩

/-- The strict criterion P2, with no prior assumption on real-rootedness of Q. -/
theorem childFirst_of_signs (hp : NegativeRow P d p) (hq : 0 < Q.leadingCoeff)
    (hdeg : Q.natDegree = e) (hd : d ≤ e) (he : e ≤ d+1)
    (hs : ∀ j ≤ d, 0 < (-1 : ℝ)^j * Q.eval (p j)) :
    ChildFirst P Q :=
  let ⟨q, hzero, hw⟩ := choose_child (child_witness hq hdeg he hp.anti hs)
  have upper : ∀ j < e, q (j+1) < p j := fun j hj ↦ (hw j hj).2.1
  have lower : ∀ j < d, p (j+1) < q (j+1) :=
    fun j hj ↦ (hw j (hj.trans_le hd)).2.2 hj
  have hsuc : ∀ j < e, q (j+1) < q j
    | 0, h => (upper 0 h).trans_eq (hp.zero.trans hzero.symm)
    | i+1, h => (upper (i+1) h).trans (lower i (Nat.lt_of_succ_lt_succ (h.trans_le he)))
  have zeros : ∀ j, 0 < j → j ≤ e → Q.eval (q j) = 0
    | 0, h, _ => (Nat.lt_irrefl _ h).elim
    | i+1, _, h => (hw i h).1
  ⟨d, e, p, q, hp, row_of_zeros (leadingCoeff_ne_zero.mp hq.ne') hdeg hzero
    (strictAntiOn_Iic_of_succ_lt hsuc) zeros, hd, he, upper, lower⟩

end Prism
end
