import Prism.Statement
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped Pointwise
open Polynomial
namespace Prism
noncomputable section
variable {k n m : ℕ} {c : Fin n → ℕ}

/-- Geometric definition of the level slice. -/
def prismSlice (k : ℕ) (c : Fin n → ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ j, 0 ≤ u j ∧ u j ≤ c j) ∧ ∑ j, u j = k}

/-- Lattice points of the geometric dilation as an actual scalar multiple of a set. -/
def dilatedFibre (k m : ℕ) (c : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {z | (fun i ↦ (z i:ℝ)) ∈ (m:ℝ) • prismSlice k c}

lemma constant_total (hn : 0 < n) (a : ℝ) : ∑ _ : Fin n, a/n = a := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma slice_center (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : ∀ i, 0 < c i) :
    (fun _ ↦ (k:ℝ)/n) ∈ prismSlice k c := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (k:ℝ)/n ≤ 1 := (div_le_one h).mpr (by exact_mod_cast (show k ≤ n by omega))
  exact ⟨fun j ↦ ⟨by positivity,hs.trans (by exact_mod_cast hp j)⟩,
    constant_total (by omega) _⟩

lemma int_total (z : Fin n → ℤ) :
    z ∈ lattice k m c ↔
      (∀ j, (0:ℝ) ≤ z j ∧ (z j:ℝ) ≤ (m:ℝ)*c j) ∧
      ∑ j, (z j:ℝ) = (m:ℝ)*k := by
  simp only [lattice,Set.mem_ofPred_eq,←Int.cast_sum]
  norm_cast

theorem geometric_lattice (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : ∀ i, 0 < c i)
    (m : ℕ) : dilatedFibre k m c = lattice k m c := by
  ext z
  rw [int_total,dilatedFibre,Set.mem_ofPred_eq,Set.mem_smul_set]
  constructor
  · rintro ⟨u,hu,he⟩
    have hz : ∀ i, (z i:ℝ) = (m:ℝ)*u i := fun i ↦ (congrFun he i).symm
    refine ⟨fun i ↦ ?_,?_⟩
    · rw [hz]
      exact ⟨mul_nonneg (by positivity) (hu.1 i).1,
        mul_le_mul_of_nonneg_left (hu.1 i).2 (by positivity)⟩
    · simp only [hz,←Finset.mul_sum,hu.2]
  · rintro ⟨ha,hb⟩
    by_cases hm : m = 0
    · subst m
      refine ⟨_,slice_center hk hn hp,?_⟩
      funext i
      have hi := ha i
      simp at hi
      simp [le_antisymm hi.2 hi.1]
    · have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      refine ⟨fun i ↦ (z i:ℝ)/m, ⟨fun i ↦ ?_,?_⟩,?_⟩
      · exact ⟨div_nonneg (ha i).1 hm'.le,(div_le_iff₀ hm').mpr
          ((ha i).2.trans_eq (mul_comm _ _))⟩
      · rw [←Finset.sum_div,hb,mul_div_cancel_left₀ _ hm'.ne']
      · funext i
        exact mul_div_cancel₀ _ hm'.ne'

def sumCoords (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum]

lemma sumCoords_full (hn : 0 < n) : (sumCoords n).range = ⊤ :=
  LinearMap.range_eq_top.mpr (fun y ↦ ⟨fun _ ↦ y/n,constant_total hn y⟩)

lemma span_subset (k : ℕ) (c : Fin n → ℕ) :
    vectorSpan ℝ (prismSlice k c) ≤ (sumCoords n).ker := by
  rw [vectorSpan_def,Submodule.span_le]
  rintro _ ⟨p,hp,q,hq,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  change sumCoords n (p-q) = 0
  rw [map_sub]
  change (∑ j, p j) - (∑ j, q j) = 0
  rw [hp.2,hq.2,sub_self]

lemma slice_room (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : ∀ i, 0 < c i)
    (z : Fin n → ℝ) (hz : ∑ i, z i = 0) :
    ∃ t : ℝ, 0 < t ∧ (fun i ↦ (k:ℝ)/n + t*z i) ∈ prismSlice k c := by
  have hk' : 0 < k := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let s := ∑ j, |z j|
  have hs : 0 < 1+s := by unfold s; positivity
  let t := ((k:ℝ)/n)/(1+s)
  have ht : 0 < t := by unfold t; positivity
  have hq : 2*((k:ℝ)/n) ≤ 1 := by
    rw [←mul_div_assoc,div_le_one hn']
    exact_mod_cast hn
  refine ⟨t,ht,fun i ↦ ?_,?_⟩
  · have h1 : |z i| ≤ s := Finset.single_le_sum (f:=fun i ↦ |z i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : |t*z i| ≤ (k:ℝ)/n := by
      rw [abs_mul,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (show |z i| ≤ 1+s by linarith only [h1]) ht.le).trans_eq
        (div_mul_cancel₀ _ hs.ne')
    have hi : (1:ℝ) ≤ c i := by exact_mod_cast hp i
    constructor <;> linarith only [abs_le.mp h2,hq,hi]
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,hz,mul_zero,add_zero]
    exact constant_total (by omega) _

lemma slice_span (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : ∀ i, 0 < c i) :
    vectorSpan ℝ (prismSlice k c) = (sumCoords n).ker := by
  refine le_antisymm (span_subset k c) ?_
  intro z hz
  obtain ⟨t,ht,hp'⟩ := slice_room hk hn hp z (LinearMap.mem_ker.mp hz)
  have h0 := vsub_mem_vectorSpan ℝ hp' (slice_center hk hn hp)
  have he : ((fun i ↦ (k:ℝ)/n + t*z i) -ᵥ fun _ ↦ (k:ℝ)/n) = t • z := by
    rw [vsub_eq_sub]
    ext i
    simp
  rw [he] at h0
  simpa only [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ (prismSlice k c)).smul_mem t⁻¹ h0

theorem slice_dimension (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : ∀ i, 0 < c i) :
    Module.finrank ℝ (affineSpan ℝ (prismSlice k c)).direction + 1 = n := by
  rw [direction_affineSpan,slice_span hk hn hp,add_comm]
  have h := (sumCoords n).finrank_range_add_finrank_ker
  rw [sumCoords_full (by omega : 0 < n),finrank_top,Module.finrank_self,Module.finrank_pi,
    Fintype.card_fin] at h
  exact h

end
end Prism

