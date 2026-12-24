import Prism.FixedSpans
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open Real

/-! The increasing phase, with its sine law and reciprocal identity. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {θ u v x z : ℝ}

def phi (θ u : ℝ) := π/2 - arctan ((u⁻¹ - cos θ)/sin θ)

lemma phi_pos (θ u : ℝ) : 0 < phi θ u := sub_pos.mpr (arctan_lt_pi_div_two _)

lemma phi_lt_pi (θ u : ℝ) : phi θ u < π :=
  have h := neg_pi_div_two_lt_arctan ((u⁻¹ - cos θ)/sin θ)
  by unfold phi; linarith only [h]

lemma phi_cont (θ : ℝ) : ContinuousOn (phi θ) (Set.Ioi 0) :=
  continuousOn_const.sub (continuous_arctan.comp_continuousOn
    (((continuousOn_id.inv₀ (fun (x : ℝ) h ↦ (show 0 < x from h).ne')).sub
      continuousOn_const).div_const _))

lemma Sector.phi_inc (g : Sector k θ) (hu : 0 < u) (h : u < v) : phi θ u < phi θ v :=
  have h1 := inv_strictAnti₀ hu h
  have h2 := div_lt_div_of_pos_right (sub_lt_sub_right h1 (Real.cos θ)) g.sin
  by unfold phi; linarith only [arctan_strictMono h2]


lemma Sector.phi_cot (g : Sector k θ) (u : ℝ) :
    Real.cos (phi θ u) * Real.sin θ = (u⁻¹ - Real.cos θ) * Real.sin (phi θ u) :=
  let a := (u⁻¹ - Real.cos θ) / Real.sin θ
  have he : Real.sin (arctan a) / Real.cos (arctan a) = a :=
    (tan_eq_sin_div_cos _).symm.trans (tan_arctan a)
  by
    rw [phi, cos_pi_div_two_sub, sin_pi_div_two_sub]
    exact (div_eq_div_iff (cos_arctan_pos a).ne' g.sin.ne').mp he

lemma Sector.phi_law (g : Sector k θ) (hu : 0 < u) :
    Real.sin (phi θ u) = u * Real.sin (phi θ u+θ) := by
  rw [sin_add, g.phi_cot, sub_mul, mul_comm (Real.cos θ), add_sub_cancel,
    ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]

lemma Sector.phi_bound (g : Sector k θ) (hu : 0 < u) : phi θ u + θ < π :=
  have hp := sin_pos_of_pos_of_lt_pi (phi_pos θ u) (phi_lt_pi θ u)
  have hs := pos_of_mul_pos_right (hp.trans_eq (g.phi_law hu)) hu.le
  lt_of_not_ge fun hh ↦
    have he := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hh)
      (by linarith only [phi_lt_pi θ u, g.half, pi_pos])
    have hit := he.trans_eq (sin_sub_pi _)
    hs.not_ge (neg_nonneg.mp hit)


lemma sine_law_unique (hθ : 0 < sin θ) (hx : 0 < x) (hx' : x < π)
    (hz : 0 < z) (hz' : z < π)
    (h1 : sin x = u * sin (x+θ)) (h2 : sin z = u * sin (z+θ)) : x = z :=
  have h3 : sin x * sin (z+θ) = sin z * sin (x+θ) :=
    calc
      _ = u * sin (x+θ) * sin (z+θ) := congrArg (· * _) h1
      _ = _ := by rw [mul_right_comm, ← h2]
  have he : sin (x-z) * sin θ = 0 := by
    rw [sin_add, sin_add] at h3
    rw [sin_sub]
    linarith only [h3]
  have hh := (mul_eq_zero.mp he).resolve_right hθ.ne'
  (lt_trichotomy x z).elim
    (fun h ↦ False.elim ((sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h)
      (by linarith only [hx, hz'])).ne hh))
    (fun h ↦ h.resolve_right fun ht ↦ (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht)
      (by linarith only [hz, hx'])).ne' hh)

lemma Sector.phi_reflect (g : Sector k θ) (hu : 0 < u) :
    phi θ u⁻¹ = π - θ - phi θ u :=
  have hl : 0 < π - θ - phi θ u := by linarith only [g.phi_bound hu]
  have hh : π - θ - phi θ u < π := by linarith only [g.pos, phi_pos θ u]
  sine_law_unique g.sin (phi_pos _ _) (phi_lt_pi _ _) hl hh
    (g.phi_law (inv_pos.mpr hu)) (by
      rw [show π - θ - phi θ u + θ = π - phi θ u by ring, sin_pi_sub,
        show π - θ - phi θ u = π-(phi θ u+θ) by ring, sin_pi_sub, g.phi_law hu,
        inv_mul_cancel_left₀ hu.ne'])


lemma Sector.phi_small (g : Sector k θ) (hu : 0 < u) (h1 : u < 1) :
    phi θ u < π/2 :=
  have he : 1 < u⁻¹ := (one_lt_inv₀ hu).mpr h1
  have hh := arctan_pos.mpr (div_pos (sub_pos.mpr ((cos_le_one θ).trans_lt he)) g.sin)
  by unfold phi; linarith only [hh]

lemma Sector.phi_first (g : Sector k θ) (hu : 0 < u) (h1 : u < 1) :
    |phi θ u - u*Real.sin θ| ≤ 4 * u^2 :=
  let p := phi θ u
  have hp : 0 < p := phi_pos _ _
  have hs : Real.sin p = u * Real.sin (p+θ) := g.phi_law hu
  have he : p ≤ 2*u := by
    linarith only [sine_half hp.le (g.phi_small hu h1).le, hs, mul_le_mul_of_nonneg_left (sin_le_one (p+θ)) hu.le]
  have hb : |Real.sin (p+θ)-Real.sin θ| ≤ p := by
    simpa only [add_sub_cancel_right, abs_of_pos hp] using Real.abs_sin_sub_sin_le (p+θ) θ
  have hc : |Real.sin p - u*Real.sin θ| ≤ u*p := by
    rw [hs, ← mul_sub, abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hb hu.le
  have ht : |p - Real.sin p| ≤ p^3/6 := by
    simpa only [abs_of_pos hp] using abs_sub_sin_le p
  have hpow := pow_le_pow_left₀ hp.le he 3
  (abs_sub_le p (Real.sin p) (u*Real.sin θ)).trans (by
    linarith only [hpow, ht, hc, sq_nonneg u, mul_le_mul_of_nonneg_left he hu.le,
      mul_le_mul_of_nonneg_right h1.le (sq_nonneg u)])

end
end Prism

