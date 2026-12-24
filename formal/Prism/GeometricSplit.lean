import Prism.Geometry

/-! The original geometric normalization and the full marked-split conclusion. -/
open Polynomial
namespace Prism
noncomputable section
variable {k n : ℕ} {c : Fin n → ℕ}

/-- Dimension plus one is computed from the affine span, and each coefficient
    uses the cardinality of the integer points of the actual set dilation. -/
def ehrhartSeriesNumerator (k : ℕ) (c : Fin n → ℕ) : PowerSeries ℝ :=
  (1-PowerSeries.X)^(Module.finrank ℝ (affineSpan ℝ (prismSlice k c)).direction+1) *
    PowerSeries.mk (fun m ↦ ((dilatedFibre k m c).ncard:ℝ))

theorem geometric_series (hk : 2 ≤ k) (hn : 2*k ≤ n) (hp : ∀ i, 0 < c i) :
    ehrhartSeriesNumerator k c = sliceSeries k c := by
  simp only [ehrhartSeriesNumerator,sliceSeries,slice_dimension hk hn hp,geometric_lattice hk hn hp]

lemma explicit_twice (k n : ℕ)
    (hn : 2^(5*10^39)*k ≤ n ∨ (10^16 ≤ k ∧ 10^64*k ≤ n)) : 2*k ≤ n := by
  have hn' : 10^64*k ≤ n := by
    rcases hn with ht|ht
    · rw [←linearC_exp] at ht
      exact (Nat.mul_le_mul_right _ linearC_lower).trans ht
    · exact ht.2
  exact (Nat.mul_le_mul_right _ (by norm_num : 2 ≤ (10:ℕ)^64)).trans hn'

theorem geometric_unit_split (k n : ℕ) (c : Fin n → ℕ) (i : Fin n)
    (hk : 2 ≤ k) (hp : ∀ j, 0 < c j) (hs : k < ∑ j, c j) (hi : 2 ≤ c i)
    (hn : 2^(5*10^39)*k ≤ n ∨ (10^16 ≤ k ∧ 10^64*k ≤ n)) :
    Module.finrank ℝ (affineSpan ℝ (prismSlice k c)).direction + 1 = n ∧
    Module.finrank ℝ (affineSpan ℝ (prismSlice k (unitSplit c i))).direction + 1 = n+1 ∧
    (∀ m, (dilatedFibre k m c).Finite ∧ (dilatedFibre k m (unitSplit c i)).Finite) ∧
    ∃ (P Q : ℝ[X]) (p q : ℕ → ℝ),
      (P : PowerSeries ℝ) = ehrhartSeriesNumerator k c ∧
      (Q : PowerSeries ℝ) = ehrhartSeriesNumerator k (unitSplit c i) ∧
      P.natDegree = n - n ⌈/⌉ k ∧ Q.natDegree = n+1 - (n+1) ⌈/⌉ k ∧
      Q.natDegree = P.natDegree + (if k ∣ n then 0 else 1) ∧
      P.eval 0 = 1 ∧ Q.eval 0 = 1 ∧ P.Splits ∧ Q.Splits ∧
      P.roots.Nodup ∧ Q.roots.Nodup ∧
      (∀ z ∈ P.roots, z < 0) ∧ (∀ z ∈ Q.roots, z < 0) ∧
      p 0 = 0 ∧ q 0 = 0 ∧ StrictAntiOn p (Set.Iic P.natDegree) ∧
      StrictAntiOn q (Set.Iic Q.natDegree) ∧
      P.roots = ((Finset.Ioc 0 P.natDegree).image p).val ∧
      Q.roots = ((Finset.Ioc 0 Q.natDegree).image q).val ∧
      (∀ j < Q.natDegree, q (j+1) < p j) ∧ (∀ j < P.natDegree, p (j+1) < q (j+1)) := by
  have h2 := explicit_twice k n hn
  have h3 := h2.trans (Nat.le_succ n)
  have hv : ∀ j, 0 < unitSplit c i j := fun j ↦
    (original_instance i hk hi hp hs).child_positive _
      ((List.mem_ofFn' _ _).mpr ⟨j,rfl⟩)
  refine ⟨slice_dimension hk h2 hp,slice_dimension hk h3 hv,fun m ↦ ?_,?_⟩
  · rw [geometric_lattice hk h2 hp,geometric_lattice hk h3 hv]
    exact ⟨lattice_finite _ _ _,lattice_finite _ _ _⟩
  · rw [geometric_series hk h2 hp,geometric_series hk h3 hv]
    exact uniform_linear_split k n c i hk hp hs hi hn

end
end Prism

