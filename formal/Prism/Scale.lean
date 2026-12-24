import Prism.Huge
open Real
/-! Common numerical scale for the large-ratio estimates. -/
namespace Prism
noncomputable section
variable {x y R T : ℝ} {k n m i j : ℕ} {v w : List ℕ}

def cut (R : ℝ) := ⌊R/100⌋₊
def rent (x : ℝ) (k : ℕ) := (k:ℝ)/x^400

structure Scale (x : ℝ) (k : ℕ) (R : ℝ) : Prop where
  huge : Huge x
  level : x^10 ≤ k
  low : (k:ℝ)/x^2 ≤ R
  high : R ≤ k

lemma Scale.pos (s : Scale x k R) : 0 < (k:ℝ) :=
  (pow_pos s.huge.pos _).trans_le s.level

lemma Scale.large (s : Scale x k R) : Large k n ↔ 10^9 ≤ aspect k n := by
  have he : 10^16 ≤ k := by
    exact_mod_cast ((le_trans (by norm_num : (10:ℝ)^16 ≤ 10^64) s.huge.lower).trans
      ((s.huge.higher (by decide)).trans s.level))
  exact ⟨fun h ↦ h.ratio,fun h ↦ ⟨he,h⟩⟩

lemma Scale.power_le (s : Scale x k R) : x^8 ≤ R :=
  (le_div_iff₀ (pow_pos s.huge.pos 2)).mpr (by rw [←pow_add];exact s.level)
    |>.trans s.low

lemma Scale.radius (s : Scale x k R) : 10^64 ≤ R :=
  (s.huge.lower.trans (s.huge.higher (by decide))).trans s.power_le

lemma Scale.rpos (s : Scale x k R) : 0 < R :=
  lt_of_lt_of_le (by norm_num) s.radius

lemma Scale.fit (s : Scale x k R) : 100*(cut R:ℝ) ≤ R := by
  have he := Nat.floor_le (div_nonneg s.rpos.le (by norm_num : (0:ℝ) ≤ 100))
  unfold cut; linarith only [he]

lemma Scale.cut_low (s : Scale x k R) : R ≤ 200*(cut R:ℝ) := by
  have he := Nat.lt_floor_add_one (R/100)
  unfold cut; linarith only [he,s.radius]

lemma Scale.big (s : Scale x k R) : 8 ≤ cut R := by
  exact_mod_cast (show (8:ℝ) ≤ cut R by linarith only [s.radius,s.cut_low])

lemma Scale.rent_small (s : Scale x k R) : rent x k ≤ dust*R := by
  have hx := s.huge.pos
  have hk := s.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left s.low dust_pos.le)
  rw [rent,dust]
  field_simp
  exact le_trans (by norm_num : (10:ℝ)^36 ≤ 10^64)
    (s.huge.lower.trans (s.huge.higher (by decide)))

lemma Scale.rent_pos (s : Scale x k R) : 0 < rent x k := div_pos s.pos (pow_pos s.huge.pos _)

lemma Scale.charge (s : Scale x k R) (hn : (n:ℝ) ≤ 2*x*k) :
    n * (32*toll x) ≤ rent x k := by
  have hx := s.huge.pos
  have hk := s.pos
  apply le_trans (mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num) s.huge.toll_pos.le))
  rw [toll,rent]
  field_simp
  have hh := s.huge.hi
  linarith only [hh,s.huge.higher (i:=99) (by decide)]

end
end Prism

