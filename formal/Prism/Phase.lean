import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith

/-! Joint sign comparison for the corrected complex amplitudes of the two rows. -/

namespace Prism

/-- A common phase and two absolute error bounds suffice, even at a very small
    inter-row displacement. -/
theorem coupled_sign {g p : ℝ}
    (hc : |Real.cos p| < 4 / 5) (hs : |g + Real.sin p| < 1 / 4) :
    g * Real.sin p < 0 := by
  nlinarith [sq_lt_sq' (abs_lt.mp hc).1 (abs_lt.mp hc).2,
    sq_lt_sq' (abs_lt.mp hs).1 (abs_lt.mp hs).2,
    Real.sin_sq_add_cos_sq p, sq_nonneg g]

/-- Recover an unscaled sign from a phase estimate of the normalized value. -/
theorem unscale {G b M p : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hc : |Real.cos p| < 4 / 5) (hs : |G / (b * M) + Real.sin p| < 1 / 4) :
    G * Real.sin p < 0 := by
  simpa only [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hb hM), zero_mul] using
    coupled_sign hc hs

/-- Formula B1 at the actual mother zero forces the child's sign. -/
theorem phase_at_root {F G a b M p : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hc : |F / M - Real.cos p| < 4 / 5)
    (hs : |(G - a * F) / (b * M) + Real.sin p| < 1 / 4) (hz : F = 0) :
    G * Real.sin p < 0 := by
  simp only [hz, zero_div, zero_sub, abs_neg, mul_zero, sub_zero] at hc hs
  exact unscale hb hM hc hs

end Prism
