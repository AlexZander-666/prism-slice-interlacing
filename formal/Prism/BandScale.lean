import Prism.BandPair
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

def realBase (k : ℕ) (u : ℝ) (v : List ℕ) := (coreAmp k v (center u)).re

def measured (k : ℕ) (u : ℝ) (v : List ℕ) :=
  (k:ℝ)/2 * rowValue k v u / realBase k u v

structure BandAccuracy (k : ℕ) (u : ℝ) (v : List ℕ) : Prop where
  pos : 0 < realBase k u v
  diff : |measured k u v - (waveSum k u v).re| ≤ ‖pole u (π/k)‖^v.length / (100*k)

lemma BandAccuracy.first (g : Thin k v.length u) (h : Instance k v w) (hv : BandAccuracy k u v) :
    |measured k u v - ‖pole u (π/k)‖^v.length * cos (v.length * phi (π/k) u)| ≤
      ‖pole u (π/k)‖^v.length/5 := by
  have he := abs_sub_le (measured k u v) (waveSum k u v).re
    (‖pole u (π/k)‖^v.length * cos (v.length * phi (π/k) u))
  have hh : ‖pole u (π/k)‖^v.length / (100*k) ≤ ‖pole u (π/k)‖^v.length / 100 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [g.big])
  linarith only [hv.diff,(g.retained h).1,he,hh,pow_nonneg (norm_nonneg (pole u (π/k))) v.length]

lemma BandAccuracy.second (g : Thin k v.length u) (h : Instance k v w)
    (hv : BandAccuracy k u v) (hw : BandAccuracy k u w) :
    |measured k u w - (pole u (π/k)).re * measured k u v +
      (pole u (π/k)).im * (‖pole u (π/k)‖^v.length * sin (v.length * phi (π/k) u))| ≤
        (pole u (π/k)).im * ‖pole u (π/k)‖^v.length/5 := by
  let D := ‖pole u (π/k)‖
  let B := (pole u (π/k)).im
  have hk := g.kp
  have hb := (sector_level h.level).pole_im_pos g.pos
  have hh : D^v.length*D/(100*k:ℝ) ≤ B*D^v.length/50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : D ≤ 2*k*B := g.pole_charge
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ D ^ v.length by unfold D; positivity)]
  have h1 := hw.diff
  rw [h.length,pow_succ] at h1
  have h2 := mul_le_mul (Complex.abs_re_le_norm (pole u (π/k))) hv.diff (abs_nonneg _)
    (norm_nonneg _)
  rw [←abs_mul,←mul_div_assoc,mul_comm D (D^v.length)] at h2
  have h3 := (g.retained h).2
  have h4 : 0 ≤ B*D^v.length := mul_nonneg hb.le (pow_nonneg (norm_nonneg _) _)
  unfold D B at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h1.trans hh),abs_le.mp (h2.trans hh),abs_le.mp h3,h4]


end
end Prism

