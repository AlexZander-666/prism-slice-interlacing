import Prism.CapLog
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

def extraIndex (inv : Bool) (n : ℕ) := if inv then 0 else n

def capSheet (inv : Bool) (k n : ℕ) (x : ℝ) (w t : ℂ) (Z : ℂ × ℂ) :=
  (∑ i ∈ range (n-1), capLog inv k (i+1) x w Z) + t * capLog inv k (extraIndex inv n) x w Z

structure Frame (x : ℝ) (k n : ℕ) : Prop where
  positive : 0 < (k:ℝ)
  multiple : (n:ℝ) = x*k
  large : 2 ≤ n

lemma Frame.aspect_of (h : Large k n) : Frame (aspect k n) k n :=
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.pos
  ⟨hk,(div_mul_cancel₀ _ hk.ne').symm,by have := h.triple;have := h.level;omega⟩

lemma Frame.within (g : Frame x k n) (hi : i ∈ range (n-1)) : (↑(i+1:ℕ):ℝ) ≤ x*k := by
  rw [←g.multiple]
  exact Nat.cast_le.mpr (by rw [mem_range] at hi;omega)

lemma Frame.end (g : Frame x k n) (inv : Bool) : (extraIndex inv n:ℝ) ≤ x*k := by
  rw [←g.multiple]
  exact Nat.cast_le.mpr (by unfold extraIndex; split <;> omega)

lemma capLog_zero (inv : Bool) (k i : ℕ) (x : ℝ) (w : ℂ) :
    capLog inv k i x w 0 = 0 := by simp [capLog,capFrac,lengthC]

lemma capSheet_zero (inv : Bool) (k n : ℕ) (x : ℝ) (w t : ℂ) :
    capSheet inv k n x w t 0 = 0 := by simp [capSheet,capLog_zero]

lemma Sliver.sheet_hol (s : Sliver x y w) (g : Frame x k n) (inv : Bool) (t : ℂ)
    (hz : ‖Z‖ < endR k x) :
    DifferentiableAt ℂ (capSheet inv k n x w t) Z :=
  (DifferentiableAt.fun_sum (fun _ hi ↦
    s.cap_hol g.positive (g.within hi) hz inv)).add
      ((s.cap_hol g.positive (g.end inv) hz inv).const_mul t)

lemma Sliver.sheet_param (s : Sliver x y w) (g : Frame x k n) (inv : Bool) (t : ℂ)
    (hz : ‖Z‖ < endR k x) :
    DifferentiableAt ℂ (fun u ↦ capSheet inv k n x u t Z) w :=
  (DifferentiableAt.fun_sum (fun _ hi ↦
    s.cap_param g.positive (g.within hi) hz inv)).add
      ((s.cap_param g.positive (g.end inv) hz inv).const_mul t)

lemma sheet_tilt (inv : Bool) (k n : ℕ) (x : ℝ) (w t : ℂ) (Z : ℂ × ℂ) :
    DifferentiableAt ℂ (fun u ↦ capSheet inv k n x w u Z) t := by
  unfold capSheet
  fun_prop

end
end Prism

