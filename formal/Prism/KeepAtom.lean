import Prism.SoftPole
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

open scoped ComplexConjugate

lemma dir_flip (hl : 0 < l) (hi : i < l) : unitDir (ray l (l-1-i)) = conj (unitDir (ray l i)) := by
  have hr : ray l (l-1-i) = 2*π - ray l i := by
    rw [ray, ray, Nat.cast_sub (by omega : i ≤ l-1), Nat.cast_sub hl,Nat.cast_one]
    have hp : (l:ℝ) ≠ 0 := (Nat.cast_pos.mpr hl).ne'
    field_simp
    ring
  rw [hr]
  apply Complex.ext
  · rw [dir_re,Real.cos_two_pi_sub,Complex.conj_re,dir_re]
  · rw [dir_im,Real.sin_two_pi_sub,Complex.conj_im,dir_im]

lemma atom_flip (hl : 0 < l) (hi : i < l) (k N j : ℕ) (u : ℝ) :
    atom k l N j (l-1-i) u = conj (atom k l N j i u) := by
  rw [atom,atom,label_ray,label_ray,map_mul,map_pow,map_pow,wave_conj hl _ hi,
    map_mul,Complex.conj_ofReal,dir_flip hl hi]

def keepTag (k N : ℕ) (u : ℝ) (p s j : ℕ) :=
  wave k u p ^ N * cutTag (coreSheet k N (rayB k u p) 0) (coreH k) s j / k

lemma Thin.keep_atom (g : Thin k n u) (hs : s ≤ coreH k) (hi : i < band k) (N j : ℕ) :
    atom k (k-s) N j i u / ↑(k-s:ℕ) = keepTag k N u i s j := by
  have hl := (g.half hs).2
  have h1 : s < k := by omega
  have hb : ‖rayB k u i‖ ≤ 1/1000 := (g.ray_mem hi).trans (by norm_num)
  have hz : ‖(s:ℂ)‖ < coreR k := by
    rw [Complex.norm_natCast]
    apply (Nat.cast_le.mpr hs).trans_lt
    show (cut (coreR k):ℝ) < _
    linarith only [g.frame.scale.fit,g.frame.scale.rpos]
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr g.large.pos.ne'
  rw [keepTag,cutTag,if_pos hs,tagPos,coreSheet_exp g.kp hz hb,atom,label_ray,wave_zoom g.pos h1 hb,
    rayB_expand g.pos h1]
  rw [div_pow]
  generalize soft (zoom k s * rayB k u i) = C
  have hm : (↑(k-s:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hu : zoom k s = (k:ℂ)/↑(k-s:ℕ) := by
    rw [zoom_ratio h1,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  rw [hu]
  field_simp


end
end Prism

