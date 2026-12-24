import Prism.NearQuot
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

def height (inv : Bool) (y : ℝ) := if inv then 1+y else 1
def htC (inv : Bool) (w : ℂ) := if inv then 1+w else 1
def offC (inv : Bool) (x : ℝ) (w : ℂ) := if inv then -(w/x) else w/x
def lengthC (inv : Bool) (x : ℝ) (w : ℂ) (Z : ℂ × ℂ) :=
  htC inv w * Z.1 + offC inv x w * Z.2
def coord (k i : ℕ) (x : ℝ) (w : ℂ) := (k:ℂ) + ((i/x:ℝ):ℂ)*w
def coordR (k i : ℕ) (x y : ℝ) := (k:ℝ)+(i/x)*y
def capFrac (inv : Bool) (k i : ℕ) (x : ℝ) (w : ℂ) (Z : ℂ × ℂ) :=
  lengthC inv x w Z / coord k i x w
def capNum (inv : Bool) (k i : ℕ) (x y : ℝ) := height inv y / coordR k i x y

lemma height_le (inv : Bool) (hy : 0 ≤ y) : 1 ≤ height inv y ∧ height inv y ≤ 1+y := by
  unfold height
  split <;> constructor <;> linarith only [hy]

lemma Sliver.ht (s : Sliver x y w) (inv : Bool) :
    ‖htC inv w - (height inv y:ℂ)‖ ≤ 1/1000 := by
  cases inv
  · norm_num [htC,height]
  · simpa only [htC,height,if_true,Complex.ofReal_add,Complex.ofReal_one,
      add_sub_add_left_eq_sub] using s.gap

lemma Sliver.ht_bound (s : Sliver x y w) (inv : Bool) :
    ‖htC inv w‖ ≤ x := by
  cases inv
  · simpa [htC] using s.huge.one
  · exact (norm_add_le (1:ℂ) w).trans
      (by rw [norm_one]; linarith only [s.norm,s.huge.hi])

lemma Sliver.off (s : Sliver x y w) (inv : Bool) : ‖offC inv x w‖ ≤ 1/10^6 := by
  have ht : ‖w/(x:ℂ)‖ ≤ 1/10^6 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.huge.pos,
      div_le_iff₀ s.huge.pos]
    linarith only [s.norm]
  cases inv <;> simpa [offC] using ht

lemma lengthC_add (inv : Bool) (x : ℝ) (w : ℂ) (Z V : ℂ × ℂ) :
    lengthC inv x w (Z+V) = lengthC inv x w Z + lengthC inv x w V := by
  simp only [lengthC,Prod.fst_add,Prod.snd_add]
  ring

lemma Sliver.length_step (s : Sliver x y w) (inv : Bool) (c : ℕ) :
    ‖lengthC inv x w (tagStep (c+1)-tagStep c)-(height inv y:ℂ)‖ ≤
      height inv y/50 := by
  rw [lengthC,tag_jump]
  have hh := (height_le inv s.start).1
  split
  · simp only [mul_one]
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith only [hh,s.ht inv,s.off inv])
  · simp only [mul_one,mul_zero,add_zero]
    linarith only [hh,s.ht inv]

lemma Sliver.length_bound (s : Sliver x y w) (inv : Bool) (Z : ℂ × ℂ) :
    ‖lengthC inv x w Z‖ ≤ 2*x*‖Z‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Prod.norm_def Z]
  have hl := mul_le_mul (s.ht_bound inv) (le_max_left ‖Z.1‖ ‖Z.2‖)
    (norm_nonneg _) s.huge.pos.le
  have hr := mul_le_mul ((s.off inv).trans (by linarith only [s.huge.hi] : 1/10^6 ≤ x))
    (le_max_right ‖Z.1‖ ‖Z.2‖) (norm_nonneg _) s.huge.pos.le
  linarith only [hl,hr]

end
end Prism

