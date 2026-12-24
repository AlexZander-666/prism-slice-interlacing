import Prism.RayRatio
open Real Finset
open scoped ComplexConjugate

/-! Subtracting the leading real part costs at most the odd ray index. -/
namespace Prism
noncomputable section

variable {k i : ℕ} {u θ : ℝ}

lemma Sector.double_chord (g : Sector k θ) :
    ‖unitDir (2*θ) - 1‖ = 2*Real.sin θ := by
  rw [norm_sub_rev]
  have he : ‖(1:ℂ) - unitDir (2*θ)‖^2 = (2*Real.sin θ)^2 := by
    have ht := dist_unit 1 (2*θ)
    rw [Complex.ofReal_one,one_mul,distSq,cos_two_mul'] at ht
    linarith only [ht,Real.sin_sq_add_cos_sq θ]
  exact (sq_eq_sq₀ (norm_nonneg _) (by have := g.sin; positivity)).mp he

lemma Sector.repeated_chord (g : Sector k θ) : ∀ i : ℕ,
    ‖unitDir ((2*(i:ℝ)+1)*θ) - unitDir θ‖ ≤ 2*i*Real.sin θ
  | 0 => by simp
  | i+1 =>
    have hh := norm_sub_le_norm_sub_add_norm_sub (unitDir ((2*(↑(i+1:ℕ):ℝ)+1)*θ))
      (unitDir ((2*(i:ℝ)+1)*θ)) (unitDir θ)
    have he : ‖unitDir ((2*(↑(i+1:ℕ):ℝ)+1)*θ) - unitDir ((2*(i:ℝ)+1)*θ)‖ =
        2*Real.sin θ := by
      rw [show (2*(↑(i+1:ℕ):ℝ)+1)*θ = (2*(i:ℝ)+1)*θ + 2*θ by push_cast;ring,
        dir_add,← mul_sub_one,norm_mul,dir_norm,one_mul,g.double_chord]
    have ha := g.repeated_chord i
    by rw [he] at hh; push_cast at hh ⊢; linarith only [hh,ha]

lemma wave_denom (hk : 0 < k) (hu : 0 < u) (hi : i < k) :
    (1:ℂ) - u * unitDir (ray k i) ≠ 0 :=
  have he := (dist_axis hk hu).trans_le (ray_dist hu hk hi)
  fun h ↦ he.ne' (by rw [← dist_unit,h,norm_zero,sq,zero_mul])

lemma wave_no_gain (hk : 0 < k) (hu : 0 < u) (hi : i < k) :
    ‖wave k u i‖ ≤ ‖pole u (π/k)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [wave,pole_sq,pole_sq]
  exact (inv_le_inv₀ ((dist_axis hk hu).trans_le (ray_dist hu hk hi)) (dist_axis hk hu)).mpr
    (ray_dist hu hk hi)


lemma wave_distance (hk : 2 ≤ k) (hu : 0 < u) (hi : i < k) :
    ‖wave k u i - pole u (π/k)‖ ≤ 2*i*(pole u (π/k)).im :=
  let θ := π/(k:ℝ)
  have h0 : 0 < k := by omega
  have g := sector_level hk
  have hn := wave_denom h0 hu hi
  have hp := wave_denom h0 hu (by omega : 0 < k)
  have he : ‖wave k u i - pole u (π/k)‖ =
      ‖wave k u i‖ * (u * ‖unitDir (ray k i)-unitDir (π/k)‖) * ‖pole u (π/k)‖ := by
    simp only [ray,Nat.cast_zero,mul_zero,zero_add,one_mul] at hp
    rw [wave, pole,pole, inv_sub_inv' hn hp,sub_sub_sub_cancel_left,←mul_sub,
      norm_mul,norm_mul, norm_mul (u:ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  have h1 := mul_le_mul_of_nonneg_left (g.repeated_chord i) hu.le
  have h2 := mul_le_mul (wave_no_gain h0 hu hi) h1 (by positivity) (norm_nonneg _)
  by
    rw [he,pole_im_formula]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg (pole u (π/k)))).trans_eq (by ring)

lemma imag_gap (z : ℂ) (hz : 0 < z.im) : ‖z - z.re‖ = z.im :=
  have hh : z - (z.re:ℂ) = z.im * Complex.I :=
    sub_eq_iff_eq_add'.mpr (Complex.re_add_im z).symm
  by rw [hh,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]

lemma wave_price (hk : 2 ≤ k) (hu : 0 < u) (hi : i < k) :
    ‖wave k u i - (pole u (π/k)).re‖ ≤ (2*i+1:ℝ)*(pole u (π/k)).im :=
  have he := imag_gap _ ((sector_level hk).pole_im_pos hu)
  (norm_sub_le_norm_sub_add_norm_sub _ (pole u (π/k)) _).trans
    (by linarith only [he,wave_distance hk hu hi])


lemma wave_conj (hk : 0 < k) (hu : ℝ) (hi : i < k) :
    wave k hu (k-1-i) = conj (wave k hu i) :=
  have hr : ray k (k-1-i) = 2*π - ray k i := by
    rw [ray,ray,Nat.cast_sub (by omega : i ≤ k-1),Nat.cast_sub hk,Nat.cast_one]
    have hx : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
    ring
  have hh : unitDir (2*π - ray k i) = conj (unitDir (ray k i)) := by
    rw [unitDir,Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,one_div,←Complex.exp_neg,
      unitDir,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  by rw [wave,wave,hr,pole,pole,hh,map_inv₀,map_sub,map_one,map_mul,Complex.conj_ofReal]

lemma folded_price (hk : 2 ≤ k) (hu : 0 < u) (hi : i ∈ Ico 1 (k-1)) :
    ‖wave k u i - (pole u (π/k)).re‖ ≤ (2*(foldRay k i:ℝ)+1)*(pole u (π/k)).im :=
  have hh : i < k := by have := mem_Ico.mp hi; omega
  if he : i ≤ k-1-i then by rw [foldRay,min_eq_left he];exact wave_price hk hu hh
  else
    have he' := wave_price hk hu (show k-1-i < k by omega)
    by
      rw [foldRay,min_eq_right (le_of_not_ge he)]
      rw [wave_conj (by omega) u hh,← Complex.conj_ofReal (pole u (π/k)).re,
        ←map_sub,Complex.norm_conj] at he'
      exact he'

end
end Prism
