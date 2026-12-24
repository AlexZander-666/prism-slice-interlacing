import Prism

open Polynomial
namespace Prism

/-- Uniform split theorem with both explicit thresholds. -/
def UniformPrismStatement : Prop :=
  ∀ (k n : ℕ) (c : Fin n → ℕ) (i : Fin n)
    (_hk : 2 ≤ k) (_hp : ∀ j, 0 < c j) (_hs : k < ∑ j, c j) (_hi : 2 ≤ c i)
    (_hn : 2^(5*10^39)*k ≤ n ∨ (10^16 ≤ k ∧ 10^64*k ≤ n)),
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
      (∀ j < Q.natDegree, q (j+1) < p j) ∧ (∀ j < P.natDegree, p (j+1) < q (j+1))

example : UniformPrismStatement := geometric_unit_split
#print axioms geometric_unit_split

end Prism
