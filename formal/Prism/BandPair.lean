import Prism.BandCost
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma Thin.second_sum (g : Thin k v.length u) (h : Instance k v w) :
    ‖waveSum k u w - (pole u (π/k)).re * waveSum k u v -
      (pole u (π/k)^(v.length+1) - (pole u (π/k)).re*pole u (π/k)^v.length)‖ ≤
      (pole u (π/k)).im * ‖pole u (π/k)‖^v.length/8 := by
  have hb := (sector_level h.level).pole_im_pos g.pos
  rw [waveSum,waveSum,mul_sum,←sum_sub_distrib]
  apply g.collect (f:=wavDiff k u v w) hb.le
  · have ht : Transport k 1 (Prism.transfer k v (center u) (rayB k u 0))
        (Prism.transfer k w (center u) (rayB k u 0)) := by
      simpa only [oddR,Nat.cast_zero,mul_zero,zero_add] using g.transfer h g.band_pos
    have he := ht.pair_main hb.le g.kp g.pole_charge (imag_gap _ hb).le
    rw [wavDiff_eq h,wave_start,
      show pole u (π/k)^(v.length+1) - (pole u (π/k)).re*pole u (π/k)^v.length =
        pole u (π/k)^v.length*(pole u (π/k) - (pole u (π/k)).re) by rw [pow_succ];ring,
      ← mul_sub,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  · intro i hi
    have hh := (mem_Ico.mp hi).2
    have hi' : i < k := by have := band_fit k;omega
    have he := (g.transfer h hh).pair hb.le g.kp (g.wave_charge hi')
      (wave_price h.level g.pos hi')
    rw [wavDiff_eq h,norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right he (by positivity)

theorem Thin.retained (g : Thin k v.length u) (h : Instance k v w) :
    |(waveSum k u v).re - ‖pole u (π/k)‖^v.length * cos (v.length * phi (π/k) u)| ≤
        ‖pole u (π/k)‖^v.length/8 ∧
    |(waveSum k u w).re - (pole u (π/k)).re * (waveSum k u v).re +
      (pole u (π/k)).im * (‖pole u (π/k)‖^v.length * sin (v.length * phi (π/k) u))| ≤
        (pole u (π/k)).im * ‖pole u (π/k)‖^v.length/8 := by
  have f := sector_level h.level
  have h1 := (Complex.abs_re_le_norm _).trans (g.first_sum h)
  have h2 := (Complex.abs_re_le_norm _).trans (g.second_sum h)
  rw [Complex.sub_re,f.pole_real g.pos] at h1
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    f.pole_correct g.pos,neg_mul,sub_neg_eq_add] at h2
  exact ⟨h1,h2⟩


end
end Prism

