import Prism.Coord
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

def capLog (inv : Bool) (k i : ℕ) (x : ℝ) (w : ℂ) (Z : ℂ × ℂ) :=
  Complex.log (1-capFrac inv k i x w Z)

lemma Sliver.cap_step (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k)
    (inv : Bool) (c : ℕ) (Z : ℂ × ℂ) :
    ‖capFrac inv k i x w (Z+(tagStep (c+1)-tagStep c))-capFrac inv k i x w Z-
      (capNum inv k i x y:ℂ)‖ ≤ capNum inv k i x y/10 := by
  unfold capFrac capNum
  rw [lengthC_add,add_div,add_sub_cancel_left]
  exact near_quot (zero_le_one.trans (height_le inv s.start).1)
    (hk.trans_le (s.coordR hi).1) (s.length_step inv c) (s.coord_gap hi)

lemma Sliver.log_step (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k)
    (inv : Bool) (c : ℕ) (hz : ‖Z‖ + 1 < endR k x) :
    let Δ := capLog inv k i x w (Z+(tagStep (c+1)-tagStep c)) - capLog inv k i x w Z
    Δ.re ≤ -(1/(k*(1+y))/2) ∧ ‖Δ‖ ≤ 4*x/k :=
  have ht := s.cap_num hk hi inv
  have he : ‖Z+(tagStep (c+1)-tagStep c)‖ < endR k x :=
    ((norm_add_le _ _).trans (add_le_add le_rfl (tag_jump_size _))).trans_lt hz
  have h1 := s.cap_bound hk hi (by linarith only [hz] : ‖Z‖<endR k x) inv
  have h2 := s.cap_bound hk hi he inv
  have h0 : 0 ≤ capNum inv k i x y :=
    (one_div_nonneg.mpr (mul_nonneg hk.le (add_nonneg zero_le_one s.start))).trans ht.1
  have hu := log_drop h1 h2 h0 (s.cap_step hk hi inv c Z)
  ⟨hu.1.trans (by linarith only [ht.1]),
    hu.2.trans ((mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))⟩

lemma Sliver.cap_hol (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k)
    (hz : ‖Z‖ < endR k x) (inv : Bool) :
    DifferentiableAt ℂ (capLog inv k i x w) Z := by
  have h1 : DifferentiableAt ℂ (lengthC inv x w) Z :=
    (differentiableAt_fst.const_mul _).add (differentiableAt_snd.const_mul _)
  have h2 : DifferentiableAt ℂ (capFrac inv k i x w) Z := by
    unfold capFrac
    simp_rw [div_eq_mul_inv]
    exact h1.mul_const _
  exact (h2.const_sub _).clog (one_sub_slit ((s.cap_bound hk hi hz inv).trans_lt (by norm_num)))

lemma Sliver.cap_param (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k)
    (hz : ‖Z‖ < endR k x) (inv : Bool) :
    DifferentiableAt ℂ (fun u ↦ capLog inv k i x u Z) w := by
  have h1 : DifferentiableAt ℂ (htC inv) w := by
    cases inv
    · exact differentiableAt_const _
    · exact differentiableAt_id.const_add _
  have h2 : DifferentiableAt ℂ (offC inv x) w := by cases inv <;> unfold offC <;> simp
  have h3 : DifferentiableAt ℂ (coord k i x) w := by unfold coord;fun_prop
  have h4 : DifferentiableAt ℂ (fun u ↦ capFrac inv k i x u Z) w :=
    ((h1.mul_const _).add (h2.mul_const _)).div h3 (s.coord_unit hk hi)
  exact (h4.const_sub _).clog (one_sub_slit ((s.cap_bound hk hi hz inv).trans_lt (by norm_num)))

end
end Prism

