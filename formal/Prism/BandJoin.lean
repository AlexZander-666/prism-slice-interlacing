import Prism.BandScale
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma divisor_fifth {S y b : ℝ} (hp : 0 < S) (h : |y-S*b| ≤ S/5) :
    |y/S - b| < 1/4 := by
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith only [hp,h]

theorem coupling_of_band (g : Thin k v.length u) (h : Instance k v w)
    (hv : BandAccuracy k u v) (hw : BandAccuracy k u w) :
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u) := by
  let a := (pole u (π/k)).re
  let b := (pole u (π/k)).im
  let S := ‖pole u (π/k)‖^v.length
  let E := realBase k u v
  let F := realBase k u w
  have he : 0 < E := hv.pos
  have hf : 0 < F := hw.pos
  have hk := g.kp
  have hb : 0 < b := (sector_level h.level).pole_im_pos g.pos
  have hs : 0 < S := pow_pos ((sector_level h.level).pole_pos g.pos) _
  have h1 := divisor_fifth hs (BandAccuracy.first g h hv)
  have h2 : |(measured k u w - a*measured k u v)/(b*S) + sin (v.length * phi (π/k) u)| <
      1/4 := by
    rw [← sub_neg_eq_add]
    apply divisor_fifth (mul_pos hb hs)
    rw [mul_neg,sub_neg_eq_add,mul_assoc]
    exact BandAccuracy.second g h hv hw
  have ha : rowValue k v u / (2*E*S/k) = measured k u v / S := by
    change rowValue k v u / (2*E*S/k) = (k:ℝ)/2 * rowValue k v u / E / S
    field_simp
  have hd : (rowValue k w u - (a*F/E)*rowValue k v u) / ((b*F/E)*(2*E*S/k)) =
      (measured k u w - a*measured k u v)/(b*S) := by
    change _ = ((k:ℝ)/2*rowValue k w u / F - a*((k:ℝ)/2 * rowValue k v u / E))/(b*S)
    field_simp
  refine ⟨a*F/E,b*F/E,2*E*S/k,by positivity,by positivity,?_,?_⟩
  · rw [←ha] at h1
    exact h1.trans (by norm_num)
  · rw [←hd] at h2
    rw [←h.length]
    exact h2


end
end Prism

