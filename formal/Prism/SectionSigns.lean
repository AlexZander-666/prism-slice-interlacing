import Prism.Oriented

open Real

/-! A root-direction test in each phase interval, with explicit error budget. -/
namespace Prism
noncomputable section
variable {k j r : ℕ} {θ y X V : ℝ}

lemma Sector.section_sample (g : Sector k θ) (hr : r < k)
    (hy : 1/8 ≤ y) (hp : sectionPhase θ r y = j * π) :
    tiny k^3 < (-1:ℝ)^j * sectionExp k r y :=
  let ⟨_, _, h1, _, hs⟩ := g.signed_bounds hr hy j
  have h' : Signs ((-1:ℝ)^j * sectionExp k r y) 0 1 (θ/4) (tiny k) := by
    simpa only [hs hp, hp, sin_nat_mul_pi, mul_zero] using h1
  h'.sample (tiny_pos g.level) g.margin

lemma interior_im (hl : j*π < sectionPhase θ r y)
    (hu : sectionPhase θ r y < (↑(j+1 : ℕ):ℝ)*π) :
    0 < (-1:ℝ)^j * (phaseAmp θ y * Real.sin (sectionPhase θ r y)) :=
  have hp := phase_index hl hu
  have ha : 0 < phaseAmp θ y := exp_pos _
  by
    rw [pow_succ, mul_neg_one, neg_mul, neg_lt_zero] at hp
    rw [mul_left_comm]
    exact mul_pos ha hp


theorem Sector.section_slope (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y)
    (hl : j*π < sectionPhase θ r y) (hu : sectionPhase θ r y < (↑(j+1 : ℕ):ℝ)*π)
    (hx : |sectionExp k r y| ≤ tiny k^3) :
    (-1:ℝ)^j * rotSum (spike k r) y 1 < -tiny k/4 :=
  let ⟨_, hs, h1, h2, _⟩ := g.signed_bounds hr hy j
  have ht : |(-1:ℝ)^j * sectionExp k r y| ≤ tiny k^3 := by
    simpa only [abs_mul, abs_neg_one_pow, one_mul] using hx
  h1.interior h2 (tiny_pos g.level) (tiny_small g.level) g.margin hs ht (interior_im hl hu)

structure CloseSection (k r : ℕ) (y X V : ℝ) : Prop where
  mother : |X-sectionExp k r y| ≤ tiny k^3/100
  marked : |V-y * rotSum (spike k r) y 1| ≤ tiny k^3/100

theorem section_at_zero (g : Sector k θ) (hr : r < k) (hy : 1/8 ≤ y)
    (hl : j*π < sectionPhase θ r y) (hu : sectionPhase θ r y < (↑(j+1 : ℕ):ℝ)*π)
    (h : CloseSection k r y X V) (hz : X = 0) : 0 < (-1:ℝ)^(j+1) * V :=
  let ⟨_, hs, h1, h2, _⟩ := g.signed_bounds hr hy j
  have he := tiny_pos g.level
  have ht : |(-1:ℝ)^j * sectionExp k r y| ≤ tiny k^3 := by
    have hm := h.mother
    rw [hz, zero_sub, abs_neg] at hm
    rw [abs_mul, abs_neg_one_pow, one_mul]
    linarith only [hm, pow_pos he 3]
  have hv : |(-1:ℝ)^j*V-y*((-1:ℝ)^j*rotSum (spike k r) y 1)| ≤ tiny k^3/100 := by
    rw [mul_left_comm y, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact h.marked
  by simpa only [pow_succ, mul_neg_one, neg_mul, neg_pos] using
    actual_at_zero h1 h2 he (tiny_small g.level) g.margin hs ht (interior_im hl hu) hy hv


def phaseY (θ : ℝ) (r j : ℕ) : ℝ :=
  if j = 0 ∧ r = 0 then 1/8 else (j*π + r*θ)/sin θ

lemma Sector.phaseY_bound (g : Sector k θ) (r j : ℕ) :
    1/8 ≤ phaseY θ r j :=
  if h : j = 0 ∧ r = 0 then (if_pos h).symm.le else
    have h' : 0 < j ∨ 0 < r := by omega
    have hh : θ ≤ j*π + r*θ :=
      h'.elim (fun hj ↦ by
        linarith only [g.half, pi_pos,
          mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j by exact_mod_cast hj) pi_pos.le,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) r) g.pos.le])
        fun hr ↦ by
          linarith only [mul_le_mul_of_nonneg_right
            (show (1:ℝ) ≤ r by exact_mod_cast hr) g.pos.le,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pi_pos.le]
    by rw [phaseY, if_neg h, le_div_iff₀ g.sin]; linarith only [g.step.2, hh, g.pos]

lemma Sector.phaseY_exact (g : Sector k θ) (h : ¬(j = 0 ∧ r = 0)) :
    sectionPhase θ r (phaseY θ r j) = j*π := by
  rw [sectionPhase, phaseY, if_neg h, div_mul_cancel₀ _ g.sin.ne', add_sub_cancel_right]

lemma Sector.phaseY_band (g : Sector k θ) (r j : ℕ) :
    j*π ≤ sectionPhase θ r (phaseY θ r j) ∧
    sectionPhase θ r (phaseY θ r j) < (↑(j+1 : ℕ):ℝ)*π :=
  if h : j = 0 ∧ r = 0 then by
    rw [phaseY, if_pos h, sectionPhase, h.1, h.2, Nat.cast_zero, zero_mul, zero_mul, sub_zero]
    exact ⟨g.step.1, by norm_num; linarith only [g.step.2, g.half, pi_pos]⟩
  else by
    rw [g.phaseY_exact h, Nat.cast_add, Nat.cast_one]
    exact ⟨le_rfl, by linarith only [pi_pos]⟩


lemma Sector.phase_strict (g : Sector k θ) (r : ℕ) : StrictMono (sectionPhase θ r) :=
  fun _ _ h ↦ by simp only [sectionPhase]; linarith only [mul_lt_mul_of_pos_right h g.sin]

lemma Sector.phaseY_strict (g : Sector k θ) (r : ℕ) : StrictMono (phaseY θ r) :=
  strictMono_nat_of_lt_succ fun i ↦ (g.phase_strict r).lt_iff_lt.mp
    (((g.phaseY_band r i).2).trans_le (g.phaseY_band r (i+1)).1)

lemma Sector.grid_sample (g : Sector k θ) (hr : r < k) (j : ℕ) :
    tiny k^3 < (-1:ℝ)^j * sectionExp k r (phaseY θ r j) :=
  if h : j = 0 ∧ r = 0 then
    have he := tiny_pos g.level
    have ht := tiny_small g.level
    have h3 := pow_le_of_le_one he.le (by linarith only [ht]) (show 3 ≠ 0 by decide)
    by
      rw [phaseY, if_pos h, h.1, h.2, pow_zero, one_mul]
      exact lt_of_lt_of_le (by linarith only [ht, h3]) (shortW_initial g.level)
  else g.section_sample hr (g.phaseY_bound r j) (g.phaseY_exact h)

lemma section_actual_sample (g : Sector k θ) (hr : r < k)
    (h : CloseSection k r (phaseY θ r j) X V) :
    0 < (-1:ℝ)^j * X :=
  have he : |(-1:ℝ)^j * (X-sectionExp k r (phaseY θ r j))| ≤ tiny k^3/100 := by
    simpa only [abs_mul, abs_neg_one_pow, one_mul] using h.mother
  by linarith only [(abs_le.mp he).1, g.grid_sample hr j, pow_pos (tiny_pos g.level) 3]

end
end Prism

