import Prism.SlowRays
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

structure Thin (k n : ℕ) (u : ℝ) : Prop where
  large : Large k n
  huge : Huge (aspect k n)
  pos : 0 < u
  bulk : inBulk k n (near u)
  slow : slow k n u

def band (k : ℕ) : ℕ := k/10^5
def center (u : ℝ) := -log u
def rayB (k : ℕ) (u : ℝ) (i : ℕ) : ℂ := (center u:ℂ) - (ray k i:ℂ)*Complex.I

lemma Thin.frame (g : Thin k n u) : BulkFrame (aspect k n) k n :=
  ⟨Frame.aspect_of g.large,core_scale g.huge g.large.pos g.slow.2⟩

lemma Thin.kp (g : Thin k n u) : 0 < (k:ℝ) := g.frame.scale.pos

lemma Thin.big (g : Thin k n u) : 10^64 ≤ (k:ℝ) :=
  g.huge.lower.trans g.frame.scale.kx

lemma Thin.size (g : Thin k n u) : 2*k ≤ n :=
  by have := g.large.triple;omega

lemma Thin.radius (g : Thin k n u) : 1/2 < u ∧ u < 2 := by
  have hh := g.slow.1
  rw [near,lt_min_iff] at hh
  exact ⟨hh.1,by
    have ht := (lt_inv_comm₀ (by norm_num) g.pos).mp hh.2
    norm_num at ht;exact ht⟩

lemma Thin.narrow (g : Thin k n u) : 1-near u ≤ 1/10^24 := by
  have he : (10:ℝ)^50 * (aspect k n) ≤ k :=
    (mul_le_mul_of_nonneg_right
      ((le_trans (by norm_num) g.huge.lower).trans (g.huge.higher (by decide : 0 < 9)))
      g.huge.pos.le).trans (by rw [←pow_succ];exact g.frame.scale.level)
  have hd := g.bulk
  unfold inBulk at hd
  have hk := g.kp
  have hl := mul_le_mul_of_nonneg_left (near_le g.pos)
    (by positivity : 0 ≤ 9*(n:ℝ))
  have hh : (1-near u)^2 ≤ (1/10^24:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^2 by positivity)
    have ht := mul_le_mul_of_nonneg_left he hk.le
    rw [←mul_assoc,mul_right_comm, g.large.recover] at ht
    linarith only [ht,hd,hl,Nat.cast_nonneg (α:=ℝ) n]
  exact le_of_sq_le_sq hh (by norm_num)

lemma Thin.band_pos (g : Thin k n u) : 0 < band k :=
  Nat.div_pos (le_trans (by norm_num) g.large.layer) (by norm_num)

lemma band_fit (k : ℕ) : 10^5*band k ≤ k := Nat.mul_div_le _ _

lemma Thin.half (g : Thin k n u) (hs : s ≤ coreH k) : k ≤ 2*(k-s) ∧ 0 < k-s := by
  have he := g.frame.scale.slim (core_radius k).le
  have hh : 10^6 * coreH k ≤ k := by exact_mod_cast he
  have hp := g.large.pos
  omega

lemma Thin.short (g : Thin k n u) (hs : s ≤ coreH k) : 2*band k ≤ k-s := by
  have h := band_fit k
  have hh := (g.half hs).1
  omega

end
end Prism

