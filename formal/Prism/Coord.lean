import Prism.CapFactor
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

lemma index_quot (hx : 0 < x) (hi : (i:ℝ) ≤ x*k) :
    0 ≤ (i:ℝ)/x ∧ (i:ℝ)/x ≤ k :=
  ⟨by positivity, (div_le_iff₀ hx).mpr (by rwa [mul_comm])⟩

lemma Sliver.coordR (s : Sliver x y w) (hi : (i:ℝ) ≤ x*k) :
    k ≤ Prism.coordR k i x y ∧ Prism.coordR k i x y ≤ k*(1+y) :=
  have hh := index_quot s.huge.pos hi
  ⟨le_add_of_nonneg_right (mul_nonneg hh.1 s.start),
    by unfold Prism.coordR;linarith only [mul_le_mul_of_nonneg_right hh.2 s.start]⟩

lemma Sliver.coord_gap (s : Sliver x y w) (hi : (i:ℝ) ≤ x*k) :
    ‖coord k i x w-(Prism.coordR k i x y:ℂ)‖ ≤ Prism.coordR k i x y/50 := by
  rw [coord,Prism.coordR,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_mul,
    add_sub_add_left_eq_sub,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := index_quot s.huge.pos hi
  rw [abs_of_nonneg hh.1]
  have hu := (s.coordR hi).1
  unfold Prism.coordR at hu
  linarith only [mul_le_mul hh.2 s.gap (norm_nonneg _) (Nat.cast_nonneg _),hu,
    Nat.cast_nonneg (α:=ℝ) k]

lemma Sliver.coord_big (s : Sliver x y w) (hi : (i:ℝ) ≤ x*k) :
    (k:ℝ)/2 ≤ ‖coord k i x w‖ :=
  have hh := (s.coordR hi).1
  (div_le_div_of_nonneg_right hh (by norm_num)).trans
    (norm_shift_real ((Nat.cast_nonneg k).trans hh) (s.coord_gap hi)).1

lemma Sliver.coord_unit (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k) :
    coord k i x w ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (k:ℝ)/2).trans_le (s.coord_big hi))

lemma Sliver.cap_bound (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k)
    (hz : ‖Z‖ < endR k x) (inv : Bool) :
    ‖capFrac inv k i x w Z‖ ≤ 1/100 := by
  rw [capFrac,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.coord_unit hk hi))]
  have hx := s.huge.pos
  have hr := end_radius k s.huge
  linarith only [s.length_bound inv Z, mul_lt_mul_of_pos_left hz hx,s.coord_big hi, hr,hk]

lemma Sliver.cap_num (s : Sliver x y w) (hk : 0 < (k:ℝ)) (hi : (i:ℝ) ≤ x*k)
    (inv : Bool) :
    1/(k*(1+y)) ≤ capNum inv k i x y ∧ capNum inv k i x y ≤ (2*x)/(k:ℝ) :=
  have hh := s.coordR hi
  have hn := height_le inv s.start
  have h0 : 0 < height inv y := zero_lt_one.trans_le hn.1
  have h1 := hk.trans_le hh.1
  ⟨div_le_div₀ h0.le hn.1 h1 hh.2, div_le_div₀
      (by linarith only [s.huge.pos]) (by linarith only [hn.2,s.high,s.huge.hi,s.start])
      hk hh.1⟩

end
end Prism

