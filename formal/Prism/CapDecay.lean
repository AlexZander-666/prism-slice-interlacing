import Prism.CapSheet
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

lemma Sliver.main_drop (s : Sliver x y w) (g : Frame x k n) (inv : Bool)
    (c : ℕ) (hz : ‖Z‖+1 < endR k x) :
    (∑ i ∈ range (n-1), (capLog inv k (i+1) x w (Z+(tagStep (c+1)-tagStep c))
      - capLog inv k (i+1) x w Z)).re ≤ -(quarter x/8) := by
  have hk := g.positive
  have hy : 0 < 1+y := add_pos_of_pos_of_nonneg zero_lt_one s.start
  rw [Complex.re_sum]
  apply (sum_le_sum (s:=range (n-1)) fun i hi ↦
    (s.log_step hk (g.within hi) inv c hz).1).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by have := g.large;omega),Nat.cast_one]
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast g.large
  have hl := mul_le_mul_of_nonneg_right s.step hk.le
  field_simp
  linarith only [hl,g.multiple,hn]

lemma Sliver.bonus (s : Sliver x y w) (g : Frame x k n) (inv : Bool)
    (c : ℕ) (hz : ‖Z‖+1 < endR k x) (ht : ‖t‖ ≤ endR k x) :
    (t*(capLog inv k (extraIndex inv n) x w (Z+(tagStep (c+1)-tagStep c))
      - capLog inv k (extraIndex inv n) x w Z)).re ≤ 1 := by
  have hk := g.positive
  have hx := s.huge.pos
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_mul ht (s.log_step hk (g.end inv) inv c hz).2 (norm_nonneg _)
    ((norm_nonneg _).trans ht)).trans
  rw [←mul_div_assoc,div_le_one hk]
  linarith only [end_radius k s.huge, hk]

theorem Sliver.profile (s : Sliver x y w) (g : Frame x k n) (inv : Bool)
    (ht : ‖t‖ ≤ endR k x) :
    Profile (capSheet inv k n x w t) tagStep (endR k x) (toll x) := by
  have hp : 0 < endR k x := div_pos g.positive (mul_pos (by norm_num) s.huge.pos)
  refine ⟨hp,s.huge.toll_pos,s.huge.toll_small,
    fun _ hz ↦ s.sheet_hol g inv t hz,tagStep_zero,tag_jump_size,?_⟩
  intro c Z hz
  have hh := s.main_drop g inv c hz
  have hu := s.bonus g inv c hz ht
  rw [Complex.norm_exp,capSheet,capSheet,add_sub_add_comm,←sum_sub_distrib,
    ←mul_sub,Complex.add_re]
  apply (Real.exp_le_exp.mpr (le_trans (add_le_add hh hu)
    (by linarith only [s.huge.quarter_big] : -(quarter x/8)+1 ≤ -(quarter x/100)))).trans
  exact s.huge.toll_le (by linarith only [s.huge.quarter_log,s.huge.quarter_pos])

theorem Sliver.parametric (s : Sliver x y w) (g : Frame x k n) (hk : x^10 ≤ k) (inv : Bool) :
    Parametric (capSheet inv k n x w) tagStep (endR k x) (toll x) :=
  ⟨(end_scale s.huge hk).enough, fun _ ht ↦ s.profile g inv ht,
    fun _ _ ↦ capSheet_zero _ _ _ _ _ _,fun _ _ _ _ ↦ sheet_tilt _ _ _ _ _ _ _⟩

end
end Prism

