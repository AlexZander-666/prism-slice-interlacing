import Prism.RayPrice
open Real Finset

/-! Summation of the explicit rational majorants. -/
namespace Prism
noncomputable section

variable {k n i : ℕ} {u x : ℝ}

def rayPart (p : ℕ) : ℝ := 1/(p:ℝ) - 1/(p+1:ℝ)

lemma rayPart_pos (hi : 0 < i) : 0 ≤ rayPart i :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (le_add_of_nonneg_right zero_le_one))

lemma rayPart_den (hi : 0 < i) :
    rayPart i * rayDen i = 10*(2*(i:ℝ)+1) := by
  unfold rayPart rayDen
  field_simp
  ring

lemma rayPart_sum (hk : 1 ≤ k) : ∑ i ∈ Ico 1 k, rayPart i ≤ 1 :=
  have he := sum_Ico_sub (fun i ↦ -(1:ℝ)/i) hk
  have hx : ∀ i, (-(1:ℝ)/↑(i+1:ℕ) - -1/i) = rayPart i := fun i ↦ by
    rw [rayPart,Nat.cast_add,Nat.cast_one];ring
  by
    simp only [hx, Nat.cast_one,div_one] at he
    rw [he]
    linarith only [show -(1:ℝ)/k ≤ 0 by apply div_nonpos_of_nonpos_of_nonneg <;> simp]

lemma rayPart_flip (k : ℕ) :
    ∑ i ∈ Ico 1 (k-1), rayPart (k-1-i) = ∑ i ∈ Ico 1 (k-1), rayPart i :=
  have hh : ∀ i ∈ Ico 1 (k-1), k-1-i ∈ Ico 1 (k-1) := fun i hi ↦
    by rw [mem_Ico] at hi ⊢;omega
  have he : ∀ i ∈ Ico 1 (k-1), k-1-(k-1-i)=i := fun i hi ↦
    by rw [mem_Ico] at hi;omega
  sum_bij' (fun i _ ↦ k-1-i) (fun i _ ↦ k-1-i) hh hh he he (fun _ _ ↦ rfl)

lemma fold_sum (hk : 2 ≤ k) : ∑ i ∈ Ico 1 (k-1), rayPart (foldRay k i) ≤ 2 :=
  have h : ∀ i ∈ Ico 1 (k-1), rayPart (foldRay k i) ≤ rayPart i + rayPart (k-1-i) :=
    fun i hi ↦
      have ht := mem_Ico.mp hi
      (le_total i (k-1-i)).elim
        (fun he ↦ by rw [foldRay,min_eq_left he];exact le_add_of_nonneg_right (rayPart_pos (by omega)))
        (fun he ↦ by rw [foldRay,min_eq_right he];exact le_add_of_nonneg_left (rayPart_pos (by omega)))
  have hu := sum_le_sum h
  by
    rw [sum_add_distrib,rayPart_flip] at hu
    linarith only [hu,rayPart_sum (show 1 ≤ k-1 by omega)]


lemma folded_majorant (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hu : 0 < u) (he : inBulk k n (near u)) (hi : i ∈ Ico 1 (k-1)) :
    (2*(foldRay k i:ℝ)+1) * exp (rayLog k (foldRay k i)) * ‖wave k u i‖^n ≤
      rayPart (foldRay k i) * (‖pole u (π/k)‖^n/10) :=
  have hp : 0 < foldRay k i := (fold_info hi).1
  have ht := mul_le_mul_of_nonneg_left (weighted_axis_ray hk hn hkn hu he hi) (rayPart_pos hp)
  by
    rw [rayWeight,← mul_assoc,←mul_assoc,rayPart_den hp] at ht
    linarith only [ht]

lemma sum_folded (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hu : 0 < u) (he : inBulk k n (near u)) :
    ∑ i ∈ Ico 1 (k-1), (2*(foldRay k i:ℝ)+1) * exp (rayLog k (foldRay k i)) *
        ‖wave k u i‖^n ≤ ‖pole u (π/k)‖^n/5 :=
  have hh := sum_le_sum (s:=Ico 1 (k-1)) (fun _ hi ↦ folded_majorant hk hn hkn hu he hi)
  have hp := mul_le_mul_of_nonneg_right (fold_sum (show 2 ≤ k by omega))
    (show 0 ≤ ‖pole u (π/k)‖^n/10 by positivity)
  by rw [←sum_mul] at hh;linarith only [hh,hp]

def rayTotal (k n : ℕ) (u : ℝ) (i : ℕ) :=
  (2*(foldRay k i:ℝ)+1) * exp (rayLog k (foldRay k i)) * ‖wave k u i‖^n

lemma raw_le_ray (k i n : ℕ) (u : ℝ) : ‖wave k u i ^ n‖ ≤ rayTotal k n u i := by
  rw [rayTotal, norm_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) (one_le_exp_iff.mpr (by unfold rayLog;positivity)))

lemma raw_pair_ray (hk : 2 ≤ k) (hu : 0 < u) (hi : i ∈ Ico 1 (k-1)) (n : ℕ) :
    ‖wave k u i ^ n * (wave k u i - (pole u (π/k)).re)‖ ≤
       (pole u (π/k)).im * rayTotal k n u i :=
  have hb := (sector_level hk).pole_im_pos hu
  have hp := mul_le_mul_of_nonneg_left (folded_price hk hu hi) (pow_nonneg (norm_nonneg (wave k u i)) n)
  have he := mul_le_mul_of_nonneg_right
    (one_le_exp_iff.mpr (by unfold rayLog;positivity : 0 ≤ rayLog k (foldRay k i)))
    (show 0 ≤ (2*(foldRay k i:ℝ)+1)*(pole u (π/k)).im*‖wave k u i‖^n by positivity)
  by rw [norm_mul,norm_pow,rayTotal]; linarith only [hp,he]


theorem joint_free (hk : 1000 ≤ k) (hn : 20000 ≤ n) (hkn : k ≤ n)
    (hu : 0 < u) (he : inBulk k n (near u)) : SmallFree k n u :=
  have h0 : 0 < k := by omega
  have h2 : 2 ≤ k := by omega
  have hh : ∑ i ∈ Ico 1 (k-1), rayTotal k n u i ≤ ‖pole u (π/k)‖^n/5 :=
    sum_folded hk hn hkn hu he
  have hp := pow_nonneg (norm_nonneg (pole u (π/k))) n
  have hb := (sector_level h2).pole_im_pos hu
  have hr := sum_le_sum (s:=Ico 1 (k-1)) (fun i _ ↦ raw_le_ray k i n u)
  have hs := sum_le_sum (s:=Ico 1 (k-1)) (fun _ hi ↦ raw_pair_ray h2 hu hi n)
  ⟨free_norm_control h0 (f:=fun i ↦ wave k u i ^ n) (by linarith only [hr,hh,hp]), by
    rw [freeDiff_sum]
    rw [←mul_sum] at hs
    exact free_norm_control h0 (by
      linarith only [hs,mul_le_mul_of_nonneg_left hh hb.le,mul_nonneg hb.le hp])⟩

end
end Prism
