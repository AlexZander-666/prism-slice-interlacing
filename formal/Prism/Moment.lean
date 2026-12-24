import Prism.TermBound

open Finset

/-! The marked factorial series is the weighted first moment of the same
    residue section. This includes the missing zero-order term when r = 0. -/
namespace Prism
noncomputable section

variable {k n r : ℕ} {y Y X V : ℝ} {A M : ℕ → ℝ}

lemma firstMoment (k r : ℕ) (y : ℝ) :
    HasSum (fun j : ℕ ↦ j * (y^j / j.factorial) * spike k r j)
      (y * rotSum (spike k r) y 1) :=
  have hs := (rot_summable (spike_le k r) y 1).hasSum.mul_left y
  have he : ∀ j : ℕ, (↑(j+1 : ℕ) : ℝ) * (y^(j+1)/(j+1).factorial) = y * (y^j/j.factorial) :=
    fun j ↦ by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp
  (hasSum_nat_add_iff' 1).mp (by
    simpa only [rotSum, sum_range_one, Nat.cast_zero, zero_mul, sub_zero, he, mul_assoc,
      Nat.add_comm 1] using hs)

lemma first_section (hr : r < k) (y : ℝ) :
    HasSum (fun j : ℕ ↦ (k*j+r:ℕ) * cycTerm k r y j) (y * rotSum (spike k r) y 1) :=
  have hk : 0 < k := by omega
  let g := fun j ↦ k*j+r
  have hg : Function.Injective g := fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel he)
  have hoff : ∀ i ∉ Set.range g, (i : ℝ) * (y^i / i.factorial) * spike k r i = 0 :=
    fun i hi ↦
      have hne : i%k ≠ r := fun he ↦ hi ⟨i/k, by simpa only [g, ← he] using Nat.div_add_mod i k⟩
      by rw [spike, if_neg hne, mul_zero]
  have he := (hg.hasSum_iff hoff).mpr (firstMoment k r y)
  by simpa only [Function.comp_def, g, spike, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    if_true, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero, cycTerm,
    mul_assoc, mul_comm ((-1 : ℝ)^_)] using he


theorem Fit.approx (h : Fit n k Y) (hr : r < k) (hy : 0 ≤ y) (hu : y ≤ Y)
    (hb : ∀ j, CoeffBounds n (k*j+r) (A j) (M j))
    (hf : HasSum (edgeTerms k r A (y/n)) X)
    (hg : HasSum (edgeTerms k r M (y/n)) V) : CloseSection k r y X V :=
  have hk := (Nat.zero_le r).trans_lt hr
  have hc : HasSum (cycTerm k r y) (sectionExp k r y) := section_progression hr y
  ⟨h.series_bound (r := r) hk hy hu hf hc fun j ↦ by
    rw [edgeTerms, cycTerm, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact (hb j).mother h.length hy,
   h.series_bound (r := r) hk hy hu hg (first_section hr y) fun j ↦ by
    rw [edgeTerms, cycTerm, mul_left_comm (↑(k*j+r:ℕ) : ℝ),
      ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact (hb j).mark h.length hy⟩

end
end Prism

