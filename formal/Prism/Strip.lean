import Prism.CapPair
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

variable {f : ℂ → ℂ} {z₀ z₁ : ℝ}

lemma disk_deriv (hr : 0 < r) (hf : ∀ t, ‖t-z‖ ≤ r → DifferentiableAt ℂ f t ∧ ‖f t‖ ≤ M) :
    ‖deriv f z‖ ≤ M/r :=
  have hd : DifferentiableOn ℂ f (closedBall z r) :=
    fun t ht ↦ (hf t (by simpa only [mem_closedBall,dist_eq_norm] using ht)).1.differentiableWithinAt
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hd.diffContOnCl_ball Set.Subset.rfl)
    fun t ht ↦ (hf t (by rw [mem_sphere,dist_eq_norm] at ht; exact ht.le)).2

lemma strip_lip (h : Huge x)
    (hf : ∀ y z, Sliver x y z → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M)
    (ha : 0 ≤ z₀) (hb : z₀ ≤ z₁) (hc : z₁*quarter x ≤ x) :
    ‖f z₁-f z₀‖ ≤ 1000*M*(z₁-z₀) := by
  have hs : ∀ y ∈ Set.Icc z₀ z₁, ∀ z : ℂ, ‖z-y‖ ≤ 1/1000 → Sliver x y z :=
    fun _ hy _ hz ↦ ⟨h,ha.trans hy.1,
      (mul_le_mul_of_nonneg_right hy.2 h.quarter_pos.le).trans hc,hz⟩
  have hd : ∀ y ∈ Set.Icc z₀ z₁, DifferentiableAt ℂ f (y:ℂ) :=
    fun y hy ↦ (hf _ _ (hs y hy y (by rw [sub_self,norm_zero];norm_num))).1
  have he : ∀ y ∈ Set.Icc z₀ z₁, ‖deriv f (y:ℂ)‖ ≤ M/(1/1000) :=
    fun y hy ↦ disk_deriv (by norm_num) (fun t ht ↦ hf _ _ (hs y hy t ht))
  have hh := (convex_Icc (𝕜:=ℝ) z₀ z₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hd y hy).hasDerivAt.comp_ofReal.hasDerivWithinAt) he
    (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)] at hh
  exact hh.trans_eq (by ring)

lemma strip_pair (g : Frame x k v.length) (h : Huge x) (hk : x^10 ≤ k)
    (hi : Instance k v l) (inv : Bool)
    (ha : 0 ≤ z₀) (hb : z₀ ≤ z₁) (hc : z₁*quarter x ≤ x) :
    ‖capL inv k v x z₁-capL inv k v x z₀‖ ≤ (k/x^200)*(z₁-z₀) ∧
    ‖capV inv k v l x z₁-capV inv k v l x z₀‖ ≤ (1/x^200)*(z₁-z₀) := by
  have ht := strip_lip (f:=capL inv k v x) h
    (fun _ _ s ↦ ⟨(s.analytic g hk hi inv).1,(s.amps g hk hi inv).2.1⟩) ha hb hc
  have hu := strip_lip (f:=capV inv k v l x) h
    (fun _ _ s ↦ ⟨(s.analytic g hk hi inv).2,(s.amps g hk hi inv).2.2⟩) ha hb hc
  have hl := h.inv_power (by linarith only [h.hi] : 1000 ≤ x) (by decide : 200 < 300)
  have hh := h.inv_power (by linarith only [h.hi] : 1000 ≤ x) (by decide : 200 < 250)
  have he : 1000*((k:ℝ)/x^300) ≤ k/x^200 :=
    by
      have hh' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
      rwa [mul_one_div,←mul_div_assoc, mul_comm (k:ℝ),mul_div_assoc] at hh'
  exact ⟨ht.trans (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hb)),
    hu.trans (mul_le_mul_of_nonneg_right (by rwa [mul_one_div]) (sub_nonneg.mpr hb))⟩

end
end Prism

