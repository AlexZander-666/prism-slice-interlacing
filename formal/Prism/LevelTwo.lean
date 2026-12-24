import Prism.Pair
open Complex Real

/-! Direct determination of the two small perturbations of the exact lead pair. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u R a b F G : ℝ} {v w : List ℕ}

lemma Instance.unit_step (h : Instance k v w) :
    0 ≤ (w.count 1 : ℝ)-v.count 1 ∧ (w.count 1 : ℝ)-v.count 1 ≤ 2 :=
  let ⟨d,c,hd,hv,hw⟩ := h.mark
  have h1 := hv.count_eq 1
  have h2 := hw.count_eq 1
  by
    rw [List.count_cons_of_ne (show d+1≠1 by omega)] at h1
    rw [List.count_cons_self, List.count_cons] at h2
    rw [h1,h2]
    split <;> push_cast <;> constructor <;> linarith

lemma double_exact (hu : 0 < u) (hn : 2 < v.length) (hv : ∀ d ∈ v, 0 < d) :
    (numerator 2 v).eval (-(u^2)) / (1-(-u^2))^v.length =
      (pole u (π/2)^v.length).re + (v.count 1:ℝ)*u^2*(1+u^2)⁻¹^v.length := by
  apply Complex.ofReal_inj.mp
  rw [negative_filter (pow_pos hu 2) (by decide : 0 < 2) hn hv,
    labels_two hv, double_main hu, show 0+1=1 by rfl, single_term hu]
  push_cast
  ring

def radius2 (u : ℝ) := ‖(1:ℂ) - u*unitDir (π/2)‖

lemma radius2_sq (u : ℝ) : radius2 u ^ 2 = 1 + u^2 := by
  rw [radius2, Complex.sq_norm, normSq_apply]
  simp only [sub_re,sub_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im,dir_re,dir_im,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

lemma radius2_pos (u : ℝ) : 0 < radius2 u :=
  have h : 0 ≤ radius2 u := norm_nonneg _
  by nlinarith only [h, radius2_sq u, sq_nonneg u]

lemma double_A (u : ℝ) : (pole u (π/2)).re = (1+u^2)⁻¹ := by
  rw [pole, inv_re, normSq_eq_norm_sq, show ‖(1:ℂ) - u*unitDir (π/2)‖ = radius2 u from rfl, radius2_sq,
    sub_re,one_re,mul_re,ofReal_re,ofReal_im,dir_re,Real.cos_pi_div_two]
  simp

lemma double_B (u : ℝ) : (pole u (π/2)).im = u*(1+u^2)⁻¹ := by
  rw [pole, inv_im, normSq_eq_norm_sq, show ‖(1:ℂ) - u*unitDir (π/2)‖ = radius2 u from rfl, radius2_sq,
    sub_im,one_im,mul_im,ofReal_re,ofReal_im,dir_im,Real.sin_pi_div_two]
  simp [div_eq_mul_inv]


lemma double_M (u : ℝ) (n : ℕ) : ‖pole u (π/2)‖^n = (radius2 u ^ n)⁻¹ := by
  rw [pole, norm_inv, inv_pow]; rfl

lemma double_sector : Sector 2 (π/2) := by
  simpa only [Nat.cast_ofNat] using sector_level (by decide : 2 ≤ 2)

lemma scale2 (u : ℝ) (n : ℕ) :
    (1+u^2)⁻¹^n = (radius2 u ^ n)⁻¹ * (radius2 u ^ n)⁻¹ := by
  rw [← radius2_sq, inv_pow, pow_right_comm, sq, mul_inv]

lemma double_first (hu : 0 < u)
    (hf : F = (pole u (π/2)^n).re + a*u^2*(1+u^2)⁻¹^n) :
    F / ‖pole u (π/2)‖^n - Real.cos (n * phi (π/2) u) = a*u^2/radius2 u^n :=
  have hr := pow_pos (radius2_pos u) n
  by
    rw [hf, double_sector.pole_real hu n, double_M, scale2]
    field_simp
    ring

lemma double_second (hu : 0 < u)
    (hf : F = (pole u (π/2)^n).re + a*u^2*(1+u^2)⁻¹^n)
    (hg : G = (pole u (π/2)^(n+1)).re + b*u^2*(1+u^2)⁻¹^(n+1)) :
    (G - (pole u (π/2)).re * F) /
       ((pole u (π/2)).im * ‖pole u (π/2)‖^n) + Real.sin (n * phi (π/2) u)
      = (b-a)*u/radius2 u^n :=
  have hi := double_sector.pole_im_pos hu
  have hr := pow_pos (radius2_pos u) n
  have hs : 0 < 1+u^2 := by positivity
  have hc := double_sector.pole_correct hu n
  by
    rw [hf,hg,mul_add,add_sub_add_comm,hc,double_A,double_B,double_M,pow_succ _ n, scale2]
    field_simp
    ring


theorem level_two_coupling (h : Instance 2 v w) (hn : 100 ≤ v.length) (hu : 0 < u) :
    Coupling 2 v w (-(u^2)) (v.length * phi (π/2) u) :=
  have hf := double_exact hu (by omega : 2 < v.length) h.positive
  have hg := double_exact hu (by rw [h.length]; omega : 2 < w.length) h.child_positive
  have h1 := h.unit_step
  have h2 : (v.count 1 : ℝ) ≤ v.length := Nat.cast_le.mpr List.count_le_length
  have hm := level_two_main hn hu (radius2_pos u) (radius2_sq u)
    (Nat.cast_nonneg (v.count 1)) h2
  have he := level_two_error hn hu (radius2_pos u) (radius2_sq u) h1.1 h1.2
  by
    rw [h.length] at hg
    exact ⟨_,_,_, double_sector.pole_im_pos hu, pow_pos (double_sector.pole_pos hu) v.length,
      by rw [double_first hu hf]; exact hm, by rw [double_second hu hf hg]; exact he⟩

theorem fixed_two : FixedMiddle 2 :=
  ⟨1,100,Nat.one_pos,fun _ _ h hn _ hu _ _ ↦
    by simpa only [Nat.cast_ofNat] using level_two_coupling h hn hu⟩

theorem level_two_covers : ∃ B, Covers 2 B :=
  fixed_two.covers (by decide)

end
end Prism
