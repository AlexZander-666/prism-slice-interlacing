import Prism.Width
open Real

/-! Reciprocal-independent phase control, using only the sine law. -/
namespace Prism
noncomputable section

variable {k n J : ℕ} {θ μ v a : ℝ} {inv : Bool}

lemma Sector.scaled_sine (g : Sector k θ) (hv : 0 < v) (hμ : (1+μ)*v = μ) :
    (1+μ) * Real.sin (phi θ v) = μ * Real.sin (phi θ v+θ) := by
  rw [g.phi_law hv,←mul_assoc,hμ]

lemma Sector.angle_le (g : Sector k θ) (hv : 0 < v) (h1 : v < 1)
    (hp : 0 < μ) (hμ : (1+μ)*v = μ) : phi θ v ≤ μ*θ :=
  have hs := g.scaled_sine hv hμ
  have ht := g.phi_small hv h1
  have ha := phi_pos θ v
  have hc := cos_pos_of_mem_Ioo (show phi θ v ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [ha,pi_pos],ht⟩)
  have he : Real.sin (phi θ v+θ) ≤ Real.sin (phi θ v)+Real.cos (phi θ v)*θ := by
    rw [Real.sin_add]
    exact add_le_add (mul_le_of_le_one_right (sin_pos_of_pos_of_lt_pi ha (phi_lt_pi _ _)).le
      (Real.cos_le_one _)) (mul_le_mul_of_nonneg_left (Real.sin_le g.pos.le) hc.le)
  have hu := mul_le_mul_of_nonneg_left he hp.le
  have hl := le_tan ha.le ht
  by
    rw [tan_eq_sin_div_cos] at hl
    exact hl.trans ((div_le_iff₀ hc).mpr (by linarith only [hu,hs]))

lemma Sector.angle_loss (g : Sector k θ) (hv : 0 < v) (h1 : v < 1)
    (hp : 0 < μ) (hμ : (1+μ)*v = μ) : μ*θ-phi θ v ≤ μ*(1+μ)^3*θ^3/6 :=
  have hs := g.scaled_sine hv hμ
  have he := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube
    (add_nonneg (phi_pos θ v).le g.pos.le)) hp.le
  have hl := mul_le_mul_of_nonneg_left (Real.sin_le (phi_pos θ v).le)
    (show 0 ≤ 1+μ by positivity)
  have ht := pow_le_pow_left₀ (add_nonneg (phi_pos θ v).le g.pos.le)
    (show phi θ v+θ ≤ (1+μ)*θ by linarith only [g.angle_le hv h1 hp hμ]) 3
  by
    linarith only [hs,he,hl,mul_le_mul_of_nonneg_left ht hp.le]


lemma Large.mu_eq (h : Large k n) (a : ℝ) : (n:ℝ)*(a/aspect k n) = k*a :=
  by rw [←h.recover,mul_assoc,mul_div_cancel₀ _ h.aspect_pos.ne']

lemma Large.mu_radius (h : Large k n) (ha : 0 < a) :
    (1+a/aspect k n)*endRadius k n a = a/aspect k n :=
  have hp := h.aspect_pos
  have hh := add_pos hp ha
  by rw [endRadius]; field_simp

lemma Large.mu_square (h : Large k n) (ha : 0 < a) (hw : width k n a ≤ 1/8) :
    (1+a/aspect k n)^2 ≤ k/4 :=
  let μ := a/aspect k n
  have hk : (10:ℝ)^16 ≤ k := by exact_mod_cast h.layer
  have hn : 0 < (k:ℝ) := Nat.cast_pos.mpr h.pos
  have h1 : a*(1+μ) ≤ 1/8*k := (div_le_iff₀ hn).mp hw
  have h2 : aspect k n*μ = a := mul_div_cancel₀ _ h.aspect_pos.ne'
  have hh := mul_le_mul_of_nonneg_right h.ratio (sq_nonneg μ)
  have ht : μ^2 ≤ (k:ℝ)/100 := by
    linarith only [h1,ha,hh,congrArg (·*μ) h2,hk]
  by change (1+μ)^2 ≤ _;linarith only [ht,hk,sq_nonneg (1-μ)]

lemma Large.angle_scale (h : Large k n) (g : Sector k θ) (ha : 0 < a)
    (hw : width k n a ≤ 1/8) :
    (n:ℝ)*((a/aspect k n)*(1+a/aspect k n)^3*θ^3/6) ≤ 1/2 :=
  let μ := a/aspect k n
  have hp := h.aspect_pos
  have ht := g.pos
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.pos
  have he : a*(1+μ) ≤ 1/8*k := (div_le_iff₀ hk).mp hw
  have hx : (1+μ)^2 ≤ k/4 := h.mu_square ha hw
  have hy := mul_le_mul he hx (sq_nonneg _) (by positivity)
  have hz := mul_le_mul_of_nonneg_right hy (show 0 ≤ (k:ℝ)*θ^3 by positivity)
  have h3 : ((k:ℝ)*θ)^3 ≤ 4^3 := by rw [g.total]; exact pow_le_pow_left₀ pi_pos.le pi_le_four 3
  have hj : (n:ℝ)*μ = k*a := h.mu_eq _
  by
    change (n:ℝ)*(μ*(1+μ)^3*θ^3/6) ≤ _
    linarith only [hz,h3,congrArg (fun t ↦ t*(1+μ)^3*θ^3) hj]


lemma Seam.phase (h : Seam inv k n J) (g : Sector k θ) :
    |(n:ℝ)*phi θ (seamV inv k n J) - (J*π + residue inv k n * θ)| ≤ 1/2 :=
  let a := abscissa inv k n J
  let μ := a/aspect k n
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.large.pos.ne'
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h.abscissa_min
  have hp : 0 < μ := div_pos ha h.large.aspect_pos
  have hμ : (1+μ)*seamV inv k n J=μ := h.large.mu_radius ha
  have hl := mul_le_mul_of_nonneg_left (g.angle_loss h.v_pos h.v_lt hp hμ)
    (Nat.cast_nonneg (α:=ℝ) n)
  have hu := mul_le_mul_of_nonneg_left (g.angle_le h.v_pos h.v_lt hp hμ)
    (Nat.cast_nonneg (α:=ℝ) n)
  have hs : (n:ℝ)*(μ*(1+μ)^3*θ^3/6) ≤ 1/2 := h.large.angle_scale g ha h.small
  have he : (n:ℝ)*(μ*θ) = J*π + residue inv k n*θ := by
    rw [←mul_assoc, show (n:ℝ)*μ = k*a from h.large.mu_eq a]
    unfold a abscissa offset
    rw [mul_add,mul_div_cancel₀ _ hk,add_mul,mul_comm (k:ℝ) (J:ℝ),
      mul_assoc, g.total]
  by rw [←he,abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu),←mul_sub];exact hl.trans hs

end
end Prism
