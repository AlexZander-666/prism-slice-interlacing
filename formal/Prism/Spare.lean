import Prism.CauchyStep
import Prism.Recursion
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d D : ℝ}

def spare (R : ℝ) (z : E) (h : ℕ) (d : ℝ) :=
  ‖z‖ + 2*(h:ℝ) + d*R ≤ R

lemma spare.le_one (hs : spare R z h d) (hr : 0 < R) : d ≤ 1 :=
  (mul_le_mul_iff_of_pos_right hr).mp
    (by unfold spare at hs; linarith only [hs,norm_nonneg z,Nat.cast_nonneg (α:=ℝ) h])

lemma spare.inside (hs : spare R z h d) (hr : 0 < R) (hd : 0 < d) :
    ‖z‖ + h < R := by
  unfold spare at hs
  linarith only [hs,mul_pos hd hr,Nat.cast_nonneg (α:=ℝ) h]

lemma spare.trans (hs : spare R z h d) (hc : c ≤ h) (hy : ‖y‖ ≤ c) :
    spare R (z+y) (h-c) d := by
  unfold spare at *
  rw [Nat.cast_sub hc]
  linarith only [hs,hy,norm_add_le z y, norm_nonneg y]

lemma spare.move (hs : spare R z h d) (hc : c ≤ h) (hy : ‖y‖ ≤ ‖z‖+c) :
    spare R y (h-c) d := by
  unfold spare at *
  rw [Nat.cast_sub hc]
  linarith only [hs,hy,Nat.cast_nonneg (α:=ℝ) c]

lemma spare.down (hs : spare R z h d) (hm : m ≤ h) :
    spare R z m d := by
  unfold spare at *
  linarith only [hs,Nat.cast_le (α:=ℝ) |>.mpr hm]

def tighten (d : ℝ) (h : ℕ) := d*(1 - 1/(2*(h:ℝ)))
def reach (R d : ℝ) (h : ℕ) := d*R/(2*(h:ℝ))

lemma tighten_bounds (hd : 0 < d) (hh : 0 < h) :
    0 < tighten d h ∧ tighten d h ≤ d ∧ (4*d)^h ≤ 2*(4*tighten d h)^h := by
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have h2 : 0 < (h:ℝ) := by linarith only [h1]
  have hx : 1/(2*(h:ℝ)) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
  have hu : 0 < 1/(2*(h:ℝ)) := by positivity
  have he := one_add_mul_le_pow (by linarith only [hx] : -(2:ℝ) ≤ -(1/(2*h))) h
  rw [←sub_eq_add_neg, mul_neg,mul_one_div,
    show (h:ℝ)/(2*h)=1/2 by field_simp] at he
  unfold tighten
  refine ⟨mul_pos hd (by linarith only [hx]),mul_le_of_le_one_right hd.le (by linarith only [hu]),?_⟩
  rw [←mul_assoc,mul_pow (4*d)]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg (by positivity : 0 ≤ 4*d) h)]

lemma spare.tight (hs : spare R z m d) (hh : 0 < h) (hm : h < m)
    (hy : ‖y‖ ≤ ‖z‖+1+reach R d h) : spare R y h (tighten d h) := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have he : tighten d h*R + reach R d h = d*R := by
    unfold tighten reach
    field_simp
    ring
  have hu : (h:ℝ)+1 ≤ m := by exact_mod_cast hm
  unfold spare at *
  linarith only [hs,hu,hy,he]

end
end Prism

