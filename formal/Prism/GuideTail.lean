import Prism.GuideStep
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

variable {J : ℕ}

lemma abscissa_nn (inv : Bool) (k n j : ℕ) : 0 ≤ abscissa inv k n j :=
  add_nonneg (Nat.cast_nonneg _) (offset_nn _ _ _)

lemma Seam.far (s : Seam inv k n J) (hj : j < J) (i : ℕ) :
    abscissa inv k n i ≤ k + |(i:ℝ)-j| := by
  have h1 := (abscissa_range s.large inv j).2
  have h2 : (j:ℝ)+1 ≤ k := by exact_mod_cast (by have := s.index;omega : j+1 ≤ k)
  unfold abscissa at *
  linarith only [h1,h2,le_abs_self ((i:ℝ)-j)]

lemma guide_tail (s : Seam inv k v.length J) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) (hj : j < J) (i : ℕ) :
    aspect k v.length * |ratio inv k v w i - guide inv k v w i| ≤
      (1+|(i:ℝ)-j|)/100 := by
  have hi := abscissa_nn inv k v.length i
  rw [guide,guidedR]
  split
  next h =>
    apply (mul_le_mul_of_nonneg_left (high_ratio s.large g hx h) hx.pos.le).trans
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (freeR_mul inv hx.pos _)
      (mul_nonneg (by norm_num) (hx.eta_pos k).le)).trans (hx.tag_small (abs_nonneg _) (s.far hj i))
  next h =>
    have he := le_of_not_ge h
    have ht := edge_four s.large hx (show abscissa inv k v.length i ≤ 2*quarter (aspect k v.length)
      by linarith only [he,hi])
    exact ((mul_le_mul_of_nonneg_left (small_ratio s.large g ht) hx.pos.le).trans
      (hx.box_small he hi)).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num))

theorem tilted_full (s : Seam inv k v.length J) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) :
    TiltedRatio (ratio inv k v w) (guide inv k v w) J (aspect k v.length) := by
  refine ⟨hx.pos,fun i ↦ ?_,fun _ hj i ↦ guide_tail s g hx hj i⟩
  rw [guide,guide,abscissa_succ]
  exact guidedR_step (Frame.aspect_of s.large) g hx (abscissa_nn _ _ _ _) inv


end
end Prism

