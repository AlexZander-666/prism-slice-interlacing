import Prism.FarWave
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma Thin.discount (g : Thin k n u) (hn : n ≤ N) :
    Prism.discount k N u ≤ toll (aspect k n) := by
  have hv := g.slow.1
  have hx : aspect k n ≤ aspect k N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)
  have hp := mul_le_mul hx hv.le (by norm_num) (g.huge.pos.le.trans hx)
  rw [Prism.discount,aspect_budget]
  exact g.huge.toll_le (by linarith only [hp,g.huge.log_tiny,g.huge.hi])

lemma Thin.long_left (g : Thin k n u) (hu : u ≤ 1) (hl : 0 < l)
    (hb : l < k) (hi : i < l) (hs : l+s ≤ k) (hn : n ≤ N) (j : ℕ) :
    smaller k l u ^ j * ‖wave l (smaller k l u) i‖ ^ N ≤
      toll (aspect k n) ^ s * ‖pole u (π/k)‖ ^ N := by
  have hk : 3 ≤ k := le_trans (by norm_num) g.large.layer
  have he := pow_le_pow_left₀ (norm_nonneg _) (radial_ray hk hl hb hi g.pos hu) N
  have hm := pow_le_one₀ (smaller_pos g.pos k l).le ((smaller_le hl hb.le g.pos hu).trans hu) (n:=j)
  have hd := (power_discount g.pos g.large.pos hs N).trans
    (pow_le_pow_left₀ (exp_pos _).le (g.discount hn) s)
  rw [near_left g.pos hu] at hd
  rw [mul_pow,mul_comm] at he
  exact (mul_le_of_le_one_left (by positivity) hm).trans (he.trans
    (mul_le_mul_of_nonneg_right hd (by positivity)))

lemma Thin.long_right (g : Thin k n u) (hu : 1 ≤ u) (hl : 0 < l)
    (hb : l < k) (hi : i < l) (hs : l+s ≤ k) (hn : n ≤ N) (hj : j ≤ s) :
    smaller k l u ^ j * ‖wave l (smaller k l u) i‖ ^ N ≤
      toll (aspect k n) ^ s * ‖pole u (π/k)‖ ^ N := by
  have hk : 3 ≤ k := le_trans (by norm_num) g.large.layer
  have hp := smaller_pos g.pos k l
  have he := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _))
    (wave_le_right g.pos hu hk hl hb hi) N
  have hd := (power_discount g.pos g.large.pos hs N).trans
    (pow_le_pow_left₀ (exp_pos _).le (g.discount hn) s)
  have hr := (reciprocal_power g.pos hu hl (by omega : l+j ≤ k) (g.size.trans hn)).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (inv_pos.mpr g.pos).le
      ((inv_le_one₀ g.pos).mpr hu)))
  rw [near_right g.pos hu] at hd
  rw [mul_pow,mul_pow,mul_pow] at he
  have hf := he.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos hp N)
  have ht := pow_nonneg g.huge.toll_pos.le s
  linarith only [mul_le_mul_of_nonneg_left hf (pow_pos hp j).le,
    mul_le_mul_of_nonneg_right hr (mul_nonneg ht (pow_nonneg (norm_nonneg (pole u (π/k))) N))]


end
end Prism

