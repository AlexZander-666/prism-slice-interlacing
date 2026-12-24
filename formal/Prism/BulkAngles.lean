import Prism.WeightedRay
open Real Finset

/-! Two quantitative distance estimates on the central interval. -/
namespace Prism
noncomputable section

variable {k n i : ℕ} {x θ v : ℝ}

def inBulk (k n : ℕ) (v : ℝ) := (k:ℝ)^2 * (1-v)^2 ≤ 9*n*v
def foldRay (k i : ℕ) := min i (k-1-i)

lemma fold_info (hi : i ∈ Ico 1 (k-1)) :
    1 ≤ foldRay k i ∧ 2*foldRay k i+1 ≤ k := by
  rw [mem_Ico] at hi
  unfold foldRay
  omega

lemma fold_cos (g : Sector k θ) (hi : i ∈ Ico 1 (k-1)) :
    cos (ray k i) = cos ((2*(foldRay k i:ℝ)+1)*θ) :=
  have h := mem_Ico.mp hi
  have hp : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : π/k = θ := (div_eq_iff hp).mpr (by rw [mul_comm];exact g.total.symm)
  if hx : i ≤ k-1-i then by rw [ray,foldRay,min_eq_left hx,he]
  else by
    rw [ray,foldRay,min_eq_right (le_of_not_ge hx),he,
      Nat.cast_sub (by omega : i ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    rw [← cos_two_pi_sub ((2*(i:ℝ)+1)*θ)]
    congr 1
    linarith only [g.total]

lemma fold_difference (g : Sector k θ) (hi : i ∈ Ico 1 (k-1)) :
    cos θ - cos (ray k i) =
      2 * sin (((foldRay k i:ℝ)+1)*θ) * sin ((foldRay k i:ℝ)*θ) := by
  let r : ℝ := foldRay k i
  rw [fold_cos g hi,cos_sub_cos,show (θ+(2*r+1)*θ)/2 = (r+1)*θ by ring,
    show (θ-(2*r+1)*θ)/2 = -(r*θ) by ring, sin_neg]
  unfold r
  ring

lemma short_arc (g : Sector k θ) (hk : 1000 ≤ k) (hx : 1 ≤ x) (hh : x ≤ 10) :
    312/100*x ≤ k * sin (x*θ) :=
  have ht : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hθ : θ ≤ 4/1000 := by
    linarith only [mul_le_mul_of_nonneg_right ht g.pos.le,g.total,pi_le_four]
  have hp : 0 < x*θ := mul_pos (by linarith only [hx]) g.pos
  have hu : x*θ ≤ 1/25 := by linarith only [mul_le_mul_of_nonneg_right hh g.pos.le,hθ]
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) hp.le
  have h3 : 999/1000*(x*θ) ≤ sin (x*θ) := by linarith only [sin_gt_sub_cube hp,h2,hp]
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) k)
  by linarith only [h4,congrArg (x*·) g.total,
    mul_le_mul_of_nonneg_left pi_gt_d2.le (show 0 ≤ x by linarith only [hx]), hx]


lemma long_arc (g : Sector k θ) (hx : 1 ≤ x) (hh : 2*x+1 ≤ k) :
    2*x ≤ k * sin (x*θ) ∧ 2*x ≤ k * sin ((x+1)*θ) :=
  have hp : 0 < x*θ := mul_pos (by linarith only [hx]) g.pos
  have ht := mul_le_mul_of_nonneg_right hh g.pos.le
  have ha := mul_le_sin hp.le (show x*θ ≤ π/2 by linarith only [ht,g.total,g.pos])
  have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) k)
  have hc : 2*x ≤ k*sin (x*θ) := by
    rw [show (k:ℝ)*(2/π*(x*θ)) = 2*x by
      rw [show (k:ℝ)*(2/π*(x*θ)) = 2*x*(k*θ)/π by ring,g.total, mul_div_cancel_right₀ _ pi_pos.ne']] at hb
    exact hb
  have he : sin (x*θ) ≤ sin ((x+1)*θ) :=
    if hl : (x+1)*θ ≤ π/2 then
      sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hp,pi_pos]) hl
        (by linarith only [g.pos])
    else by
      rw [← sin_pi_sub ((x+1)*θ)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hp,pi_pos])
        (by linarith only [hl]) (by linarith only [ht,g.total])
  ⟨hc,hc.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩

lemma bulk_dist (g : Sector k θ) (hn : 20000 ≤ n) (hv : 0 < v)
    (he : inBulk k n v) :
    (k:ℝ)^2 * distSq v θ ≤ 901/100 * n * v :=
  have hp : (20000:ℝ) ≤ n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=θ))
    (mul_nonneg (sq_nonneg (k:ℝ)) hv.le)
  have hs : (k:ℝ)^2*θ^2 ≤ 16 := by
    rw [←mul_pow,g.total];exact (pow_le_pow_left₀ pi_pos.le pi_le_four 2).trans_eq (by norm_num)
  have ht := mul_le_mul_of_nonneg_right hs hv.le
  by
    unfold inBulk at he
    unfold distSq
    linarith only [hh,ht,he,mul_le_mul_of_nonneg_right hp hv.le,hv]


def rayGain (k i : ℕ) (v : ℝ) :=
  2*v*(cos (π/k) - cos (ray k i))/distSq v (π/k)

lemma apply_gap {b : ℝ} (hk : 2 ≤ k) (hn : 20000 ≤ n) (hv : 0 < v)
    (he : inBulk k n v) (hb : 0 ≤ b)
    (hg : 901/100*b ≤ 2*(k:ℝ)^2*(cos (π/k)-cos (ray k i))) :
    b ≤ n*rayGain k i v :=
  have ht := mul_le_mul_of_nonneg_right (bulk_dist (sector_level hk) hn hv he) hb
  have hx := mul_le_mul_of_nonneg_right hg (show 0 ≤ n*v by positivity)
  have hp : 0 < k := by omega
  by
    rw [rayGain,←mul_div_assoc,le_div_iff₀ (dist_axis hp hv)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(k:ℝ)^2 by positivity)
    linarith only [ht,hx]

lemma short_gap (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hv : 0 < v)
    (he : inBulk k n v) (hi : i ∈ Ico 1 (k-1)) (ha : foldRay k i < 10) :
    43/10*((foldRay k i:ℝ)*(foldRay k i+1:ℝ)) ≤ n*rayGain k i v :=
  have g := sector_level (show 2 ≤ k by omega)
  have h1 : (1:ℝ) ≤ foldRay k i := by exact_mod_cast (fold_info hi).1
  have h2 : (foldRay k i:ℝ)+1 ≤ 10 := by exact_mod_cast ha
  have hl := short_arc g hk h1 (by linarith only [h2])
  have hr := short_arc g hk (by linarith only [h1]) h2
  have ht := mul_le_mul hl hr (by positivity) (le_trans (by positivity) hl)
  apply_gap g.level hn hv he (by positivity) (by
    rw [fold_difference g hi]
    linarith only [ht,show 0 ≤ (foldRay k i:ℝ)*(foldRay k i+1:ℝ) by positivity])

lemma long_gap (hk : 2 ≤ k) (hn : 20000 ≤ n) (hv : 0 < v)
    (he : inBulk k n v) (hi : i ∈ Ico 1 (k-1)) :
    17/10*(foldRay k i:ℝ)^2 ≤ n*rayGain k i v :=
  have g := sector_level hk
  have h1 : (1:ℝ) ≤ foldRay k i := by exact_mod_cast (fold_info hi).1
  have h2 : 2*(foldRay k i:ℝ)+1 ≤ k := by exact_mod_cast (fold_info hi).2
  have ⟨hl,hr⟩ := long_arc g h1 h2
  have ht := mul_le_mul hl hr (by positivity) (le_trans (by positivity) hl)
  apply_gap hk hn hv he (by positivity) (by
    rw [fold_difference g hi]
    linarith only [ht,sq_nonneg (foldRay k i:ℝ)])

end
end Prism
