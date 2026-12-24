import Prism.Final
import Mathlib.Data.Set.Card
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-! A statement over integer lattice points in finite-dimensional coordinates.
    This interface is independent of the representation of the proof by lists. -/

open Polynomial

namespace Prism
noncomputable section
variable {n k m : ℕ} {c : Fin n → ℕ}

/-- The exact closed dilation, including m = 0. -/
def lattice (k m : ℕ) (c : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {z | (∀ j, 0 ≤ z j ∧ z j ≤ (m:ℤ)*c j) ∧ ∑ j, z j = (m:ℤ)*k}

lemma coordinates_iff {y : Fin n → ℕ} :
    List.ofFn y ∈ fibre 0 m (List.ofFn c) ((m:ℤ)*k) ↔
      (∀ i, y i ≤ m*c i) ∧ ∑ i, y i = m*k := by
  rw [closed_points,List.forall₂_iff_get,Fin.sum_ofFn]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    obtain ⟨i,hi⟩ := i
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using
      h.2 i (by simpa using hi) (by simpa using hi)
  · intro h
    refine ⟨by simp,fun i h₁ h₂ ↦ ?_⟩
    simpa only [List.get_ofFn,Fin.cast_mk] using h ⟨i,by simpa using h₁⟩

lemma lift_coordinates {y : Fin n → ℕ}
    (h : List.ofFn y ∈ fibre 0 m (List.ofFn c) ((m:ℤ)*k)) :
    (fun i ↦ (y i:ℤ)) ∈ lattice k m c := by
  have ⟨ha,hb⟩ := coordinates_iff.mp h
  change (∀ i, 0 ≤ (y i:ℤ) ∧ (y i:ℤ) ≤ (m:ℤ)*c i) ∧ ∑ i, (y i:ℤ) = (m:ℤ)*k
  exact ⟨fun i ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast ha i⟩,by exact_mod_cast hb⟩

lemma original_coordinates {z : Fin n → ℤ} (h : z ∈ lattice k m c) :
    List.ofFn (fun i ↦ (z i).toNat) ∈ fibre 0 m (List.ofFn c) ((m:ℤ)*k) := by
  obtain ⟨ha,hb⟩ := h
  rw [coordinates_iff]
  constructor
  · intro i
    apply Int.toNat_le.mpr
    simpa only [Nat.cast_mul] using (ha i).2
  · have he : (∑ i, ((z i).toNat:ℤ)) = (m:ℤ)*k := by
      simpa only [Int.toNat_of_nonneg (ha _).1] using hb
    exact_mod_cast he

lemma coords_surjective {a : List ℕ}
    (h : a ∈ fibre 0 m (List.ofFn c) ((m:ℤ)*k)) :
    ∃ y : Fin n → ℕ, List.ofFn y = a := by
  have hl := (closed_points _ |>.mp h).1.length_eq.trans (List.length_ofFn)
  exact ⟨_,(List.ofFn_congr hl a.get).symm.trans (List.ofFn_get _)⟩

lemma coordinate_injection :
    Set.InjOn (fun z : Fin n → ℤ ↦ List.ofFn (fun i ↦ (z i).toNat)) (lattice k m c) := by
  intro a ha b hb he
  funext i
  have hi := congrFun (List.ofFn_injective he) i
  exact (Int.toNat_of_nonneg (ha.1 i).1).symm.trans
    ((congrArg (Nat.cast : ℕ → ℤ) hi).trans (Int.toNat_of_nonneg (hb.1 i).1))

theorem lattice_size (k m : ℕ) (c : Fin n → ℕ) :
    (lattice k m c).ncard = count 0 m k (List.ofFn c) := by
  unfold count ways
  rw [←Set.ncard_coe_finset]
  apply Set.ncard_congr (fun z _ ↦ List.ofFn (fun i ↦ (z i).toNat))
  · exact fun _ h ↦ original_coordinates h
  · exact fun _ _ ha hb he ↦ coordinate_injection ha hb he
  · intro a ha
    obtain ⟨y,rfl⟩ := coords_surjective ha
    exact ⟨_,lift_coordinates ha,by simp⟩

theorem lattice_finite (k m : ℕ) (c : Fin n → ℕ) : (lattice k m c).Finite := by
  exact Set.Finite.of_injOn (t:=(fibre 0 m (List.ofFn c) ((m:ℤ)*k) : Set (List ℕ)))
    (fun _ h ↦ original_coordinates h) coordinate_injection (Finset.finite_toSet _)

end
end Prism
