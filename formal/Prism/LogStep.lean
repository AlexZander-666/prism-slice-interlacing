import Prism.Spare
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d M : ℝ} {g : E → ℂ}

def dust : ℝ := 1/10^36
lemma dust_pos : 0 < dust := by norm_num [dust]

def Spun (f : E → ℂ) (a : ℕ → E) (R : ℝ) (v : List ℕ) (h : ℕ) : Prop :=
  ∀ z d, 0 < d → spare R z h d →
    ‖coeff h (spin (zed f a v z))‖ *(4*d)^h ≤ dust*R*d*curve h

lemma log_step (hg : ∀ y, ‖y‖+h < R → DifferentiableAt ℂ g y)
    (hi : ∀ y d, 0 < d → spare R y h d →
      ‖g y‖*(4*d)^h ≤ dust*R*d*curve h)
    (hr : 0 < R) (hd : 0 < d) (hs : spare R z m d)
    (hh : 0 < h) (hm : h < m) (hy : ‖y‖ ≤ 1) :
    ‖g (z+y)-g z‖*(4*d)^h ≤ (h:ℝ)*(4*dust)*curve h :=
  let q := tighten d h
  let M := dust*R*d*curve h/(4*q)^h
  have ⟨hp,ha,hv⟩ := tighten_bounds hd hh
  have h₀ : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have hq : 0 < q := hp
  have hx : 0 < reach R d h := by unfold reach; positivity
  have h₁ : ∀ w, ‖w‖ ≤ ‖z‖+1+reach R d h →
      DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M := fun w hw ↦
    have ht := hs.tight hh hm hw
    ⟨hg _ (ht.inside hr hp), (le_div_iff₀ (by positivity : 0 < (4*q)^h)).mpr
      ((hi _ _ hp ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (mul_nonneg dust_pos.le hr.le)) (curve_pos h).le))⟩
  have hdust := dust_pos
  have hl := curve_pos h
  have ht : 0 < M := by unfold M; positivity
  (mul_le_mul (cauchy_unit hx hy h₁) hv (by positivity) (div_nonneg ht.le hx.le)).trans_eq
    (by change M/reach R d h * (2*(4*q)^h) = _
        unfold M reach
        field_simp
        ring)

lemma spun_delta (hf : ∀ y, ‖y‖ < R → DifferentiableAt ℂ f y)
    (ha : ∀ c, ‖a c‖ ≤ c) (hv : ∀ e ∈ v, 0 < e)
    (hr : 0 < R) (hd : 0 < d) (hs : spare R z m d)
    (hi : ∀ j < m, Spun f a R v j)
    (hh : 0 < h) (hm : h < m) (hy : ‖y‖ ≤ 1) :
    ‖coeff h (spin (zed f a v (z+y)) - spin (zed f a v z))‖*(4*d)^h ≤
      (h:ℝ)*(4*dust)*curve h := by
  rw [map_sub]
  exact log_step (g:=fun u ↦ coeff h (spin (zed f a v u)))
    (fun _ hz ↦ spin_diff hf ha hv hz) (hi h hm) hr hd hs hh hm hy

end
end Prism

