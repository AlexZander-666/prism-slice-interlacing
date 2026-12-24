import Prism.LogStep
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d p : ℝ}

structure Profile (f : E → ℂ) (a : ℕ → E) (R p : ℝ) : Prop where
  pos : 0 < R
  fee : 0 < p
  low : p ≤ 1/10^6
  hol : ∀ y, ‖y‖ < R → DifferentiableAt ℂ f y
  zero : a 0 = 0
  jump : ∀ c, ‖a (c+1) - a c‖ ≤ 1
  decay : ∀ c z, ‖z‖+1 < R →
    ‖Complex.exp (f (z+(a (c+1)-a c)) - f z)‖ ≤ p

omit [NormedSpace ℂ E] in
lemma jump_size (hz : a 0 = 0) (ha : ∀ i, ‖a (i+1) - a i‖ ≤ 1) (c : ℕ) :
    ‖a c‖ ≤ c := by
  induction c with
  | zero => simp [hz]
  | succ c ih =>
    rw [←sub_add_cancel (a (c+1)) (a c),Nat.cast_add_one,add_comm (c:ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (ha _) ih)

lemma Profile.size (b : Profile f a R p) (c : ℕ) : ‖a c‖ ≤ c := jump_size b.zero b.jump c

def changeZ (f : E → ℂ) (a : ℕ → E) (v : List ℕ) (z y : E) :=
  zed f a v (z+y) * (zed f a v z)⁻¹

omit [NormedSpace ℂ E] in
lemma changeZ_zero (hv : ∀ d ∈ v, 0 < d) (f : E → ℂ) (a : ℕ → E) (z y : E) :
    coeff 0 (changeZ f a v z y) = Complex.exp (f (z+y)-f z) := by
  rw [changeZ,coeff_zero_eq_constantCoeff,map_mul,constantCoeff_inv,
    zed_constant f a hv,zed_constant f a hv,Complex.exp_sub,div_eq_mul_inv]

omit [NormedSpace ℂ E] in
lemma changeZ_add (hv : ∀ d ∈ v, 0 < d) (f : E → ℂ) (a : ℕ → E) (z y t : E) :
    changeZ f a v z (y+t) = changeZ f a v z y * changeZ f a v (z+y) t := by
  unfold changeZ
  rw [←add_assoc]
  have hu := PowerSeries.mul_inv_cancel _ (zed_unit f a hv (z+y))
  linear_combination -(zed f a v (z+y+t) * (zed f a v z)⁻¹) * hu

lemma Profile.jump_major (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (hd : 0 < d) (hs : spare R z (m+1) d)
    (hi : ∀ j ≤ m, Spun f a R v j) (c : ℕ) :
    Major (changeZ f a v z (a (c+1)-a c)) m (4*d) p := by
  let y := a (c+1)-a c
  have ht := hs.inside b.pos hd
  rw [Nat.cast_add_one] at ht
  refine major_turn (by positivity) ?_ ?_
    (turn_ratio (zed_unit f a hv (z+y)) (zed f a v z)) ?_
  · rw [changeZ_zero hv]
    exact b.decay c z (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  · rw [map_sub,spin_zero,spin_zero,sub_self]
  · intro j hj
    by_cases hh : j = 0
    · rw [hh,map_sub,spin_zero,spin_zero,sub_self,norm_zero,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact (spun_delta b.hol b.size hv b.pos hd hs (fun i h ↦ hi i (by omega))
      (by omega : 0 < j) (by omega) (b.jump c)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by norm_num [dust] : 4*dust ≤ 1/16) (Nat.cast_nonneg _)) (curve_pos j).le)

end
end Prism

