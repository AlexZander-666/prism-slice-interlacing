import Prism.ThinPoints
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma Thin.pole_min (g : Thin k n u) : 10^12 ≤ ‖pole u (π/k)‖ := by
  have hh := Complex.norm_exp_sub_one_le (x:=-rayB k u 0)
    (by rw [norm_neg];linarith only [g.ray_small])
  rw [rayB_exp g.pos,norm_sub_rev,norm_neg] at hh
  have hp := norm_pos_iff.mpr (wave_denom g.large.pos g.pos g.large.pos)
  rw [←wave_start, wave,pole,norm_inv,←one_div,le_div_iff₀ hp]
  linarith only [hh,g.ray_small]

lemma Thin.pole_charge (g : Thin k n u) : ‖pole u (π/k)‖ ≤ 2*k*(pole u (π/k)).im := by
  have hh := (sector_level g.large.level).pole_price g.pos (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) g.radius.1.le
  linarith only [hh]

lemma Thin.wave_charge (g : Thin k n u) (hi : i < k) :
    ‖wave k u i‖ ≤ 2*k*(pole u (π/k)).im :=
  (wave_no_gain g.large.pos g.pos hi).trans g.pole_charge

lemma Thin.transfer (g : Thin k v.length u) (h : Instance k v w) (hi : i < band k) :
    Transport k (oddR i) (transfer k v (center u) (rayB k u i))
      (transfer k w (center u) (rayB k u i)) :=
  g.frame.prices h g.center_mem (g.ray_mem hi) (oddR_pos _) (g.ray_price i)

lemma Thin.ray_paid (g : Thin k n u) (hi : i ∈ Ico 1 (band k)) :
    oddR i * allowance (oddR i) * ‖wave k u i‖^n ≤
      rayPart i * (‖pole u (π/k)‖^n/10) := by
  rw [mem_Ico] at hi
  have hi1 := hi.1
  have hl := band_fit k
  have hu : i ∈ Ico 1 (k-1) := mem_Ico.mpr ⟨hi1, by omega⟩
  have hc : foldRay k i = i := min_eq_left (by omega)
  have hk : 1000 ≤ k := le_trans (by norm_num) g.large.layer
  have hn : 20000 ≤ n := by have := g.large.layer;have := g.size;omega
  have ht := weighted_odd_abs hk hn (by have := g.size;omega) g.pos g.bulk hu
  rw [hc] at ht
  have hh := mul_le_mul_of_nonneg_left ht (rayPart_pos hi1)
  rw [←mul_assoc,←mul_assoc,rayPart_den hi1] at hh
  unfold oddR at *
  linarith only [hh]


end
end Prism

