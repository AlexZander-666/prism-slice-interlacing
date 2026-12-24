import Prism.ImagRatio

open Finset Real

/-! Shift the section by an integer number of phase cells. -/
namespace Prism
noncomputable section

variable {k r j : ℕ} {a : ℕ → ℝ} {θ y b : ℝ}

lemma abs_one_sq (hb : |b| = 1) : b*b = 1 := by
  rw [← sq, ← sq_abs, hb, one_pow]

lemma OneChange.scale (h : OneChange a k) (hb : |b| = 1) :
    OneChange (fun i ↦ b * a i) k :=
  let ⟨q, σ, hs⟩ := h
  have he : ∀ i, σ*b*(b*a i) = σ*a i :=
    fun _ ↦ by rw [mul_assoc, ← mul_assoc b, abs_one_sq hb, one_mul]
  ⟨q, σ*b, by rw [abs_mul, hs.sign, hb, one_mul], hs.start, hs.stop,
    fun i hi ↦ (hs.left i hi).trans_eq (he i).symm,
    fun i hi hi' ↦ (he i).trans_le (hs.right i hi hi')⟩

def shifted (k r j : ℕ) (y : ℝ) (i : ℕ) :=
  (-1:ℝ)^j * rotSum (spike k r) (y-1/8) i

def sectionPhase (θ : ℝ) (r : ℕ) (y : ℝ) := y * sin θ - r*θ

def phaseAmp (θ : ℝ) (y : ℝ) := exp ((y-1/8)*cos θ)

lemma Sector.oriented (g : Sector k θ) (hy : 1/8 ≤ y) (j r : ℕ) :
    OneChange (shifted k r j y) k :=
  (cyclic_switch (show 0 < k by have := g.level; omega) r (sub_nonneg.mpr hy)).scale
    (abs_neg_one_pow j)

lemma Sector.mass (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y) (j : ℕ) :
    1 ≤ ∑ i ∈ range k, |shifted k r j y i| := by
  simpa only [shifted, abs_mul, abs_neg_one_pow, one_mul] using
    turnSum_mass g.total hr hy g.cos


lemma Sector.sine_projection (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y) (j : ℕ) :
    (∑ i ∈ range k, Real.sin (1/8 * Real.sin θ - i*θ) * shifted k r j y i) =
      (-1:ℝ)^j * (phaseAmp θ y * Real.sin (sectionPhase θ r y)) :=
  have h := (turnSum_im _ _ _ _).symm.trans (turnSum_phase g.total hr hy)
  by simpa only [shifted, phaseAmp, sectionPhase, mul_sum, mul_left_comm ((-1:ℝ)^j)] using
    congrArg (((-1:ℝ)^j) * ·) h

lemma Sector.cosine_projection (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y) (j : ℕ) :
    (∑ i ∈ range k, Real.cos (1/8 * Real.sin θ - i*θ) * shifted k r j y i) =
      (-1:ℝ)^j * (phaseAmp θ y * Real.cos (sectionPhase θ r y)) :=
  have h := (turnSum_re _ _ _ _).symm.trans (turnSum_real g.total hr hy)
  by simpa only [shifted, phaseAmp, sectionPhase, mul_sum, mul_left_comm ((-1:ℝ)^j)] using
    congrArg (((-1:ℝ)^j) * ·) h

lemma Sector.section_value (g : Sector k θ) (r j : ℕ) (y : ℝ) :
    (-1:ℝ)^j * sectionExp k r y =
      ∑ i ∈ range k, shortW k i * shifted k r j y i :=
  have hk : 0 < k := by have := g.level; omega
  by simpa only [shortW, shifted, mul_sum, mul_left_comm ((-1:ℝ)^j)] using
    congrArg (((-1:ℝ)^j) * ·) (section_convolution hk r (1/8) y).1

lemma Sector.derivative_value (g : Sector k θ) (r j : ℕ) (y : ℝ) :
    -((-1:ℝ)^j * rotSum (spike k r) y 1) =
      ∑ i ∈ range k, negD k i * shortW k i * shifted k r j y i := by
  simpa only [shifted, mul_sum, mul_left_comm ((-1:ℝ)^j), mul_neg] using
    congrArg (((-1:ℝ)^j) * ·) (negative_half g.level r y)


lemma Sector.imag_value (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y) (j : ℕ) :
    (-1:ℝ)^j * (phaseAmp θ y * Real.sin (sectionPhase θ r y)) =
      ∑ i ∈ range k, imagZ k θ i * shortW k i * shifted k r j y i :=
  (g.sine_projection hr hy j).symm.trans (sum_congr rfl fun i hi ↦ by
    rw [imagZ, div_mul_cancel₀ _ (shortW_pos g.level (mem_range.mp hi)).ne'])

/-- Quantitative comparison and the meaning of its orientation. -/
theorem Sector.signed_bounds (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y) (j : ℕ) :
    ∃ σ : ℝ, |σ| = 1 ∧
      Signs ((-1:ℝ)^j * sectionExp k r y)
        ((-1:ℝ)^j * (phaseAmp θ y * Real.sin (sectionPhase θ r y))) σ (θ/4) (tiny k) ∧
      Signs ((-1:ℝ)^j * sectionExp k r y) (-((-1:ℝ)^j * rotSum (spike k r) y 1))
        σ (1/2) (tiny k) ∧
      (sectionPhase θ r y = j * π → σ = 1) :=
  let ⟨q, σ, h⟩ := g.oriented hy j r
  have he := tiny_pos g.level
  have he1 : tiny k ≤ 1 := by linarith only [tiny_small g.level]
  have hm := g.mass hr hy j
  have hw := fun i hi ↦ shortW_tiny g.level (i := i) hi
  have ha : 0 < phaseAmp θ y := exp_pos _
  have hv := g.section_value r j y
  ⟨σ, h.sign, ⟨g.imagZ_order.separate h g.level he he1 hw hm hv (g.imag_value hr hy j)⟩,
    ⟨(negD_order g.level).separate h g.level he he1 hw hm hv (g.derivative_value r j y)⟩,
    fun hp ↦ h.aligned g.pos g.total g.step.1 g.step.2 hm (by
      rw [g.cosine_projection hr hy, hp, cos_nat_mul_pi, mul_left_comm, abs_one_sq
        (abs_neg_one_pow j), mul_one]
      exact ha) (by rw [g.sine_projection hr hy, hp, sin_nat_mul_pi, mul_zero, mul_zero])⟩

end
end Prism

