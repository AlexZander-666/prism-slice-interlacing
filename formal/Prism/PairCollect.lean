import Prism.PairExact
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {J : ℕ}
variable {A B N u K X Y : ℝ}

lemma freeStep_pair (h : Large k n) (inv : Bool) (j : ℕ) :
    freeStep inv k n j + freeStep inv k n (j+1) =
      ∑ i ∈ range k, (partSlope n ((edgeT inv k n (j+1):ℝ)-i) +
        partSlope n ((edgeT inv k n (j+1):ℝ)+1+i)) := by
  rw [freeStep_sum h,freeStep_sum h,←sum_range_reflect,←sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hp := h.pos
  rw [mem_range] at hi
  rw [edgeT_succ,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub hp,Nat.cast_one]
  congr 2 <;> ring

lemma freeStep_pair_cost (s : Seam inv k n (j+1)) :
    let A := (edgeT inv k n (j+1):ℝ)
    |freeStep inv k n j + freeStep inv k n (j+1) - (k:ℝ)*(2*log ((A+n)/A))| ≤
      1/25000 := by
  let A := (edgeT inv k n (j+1):ℝ)
  let f := fun i : ℕ ↦ partSlope n (A-i) + partSlope n (A+1+i)
  let b := 2*log ((A+n)/A)
  have hk := (Frame.aspect_of s.large).positive
  have ha : (10:ℝ)^6*k ≤ A := seam_mass s
  have hp : 0 < A := by linarith only [hk,ha]
  have hg : (k:ℝ)^2*n/(A*(A+n)) ≤ 9 :=
    (freq_mass s.large inv s.positive).trans_le (s.freq_max le_rfl)
  have hh : |∑ i ∈ range k, (f i - b)| ≤ ∑ _i ∈ range k, 40/A := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i hi ↦ pair_approx hp (Nat.cast_nonneg _) (Nat.cast_nonneg i)
      (by exact_mod_cast (show i+1 ≤ k from mem_range.mp hi)) (by linarith only [hk,ha]) hg
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
  have he : (k:ℝ)*(40/A) ≤ 1/25000 := by
    rw [←mul_div_assoc,div_le_div_iff₀ hp (by norm_num)]
    linarith only [ha]
  dsimp only
  rw [freeStep_pair s.large]
  exact hh.trans he

lemma seam_inv_eq (s : Seam inv k n J) :
    let A := (edgeT inv k n J:ℝ)
    (A+n)/A = (seamV inv k n J)⁻¹ := by
  have hx := s.large.aspect_pos
  have hk := (Frame.aspect_of s.large).positive
  have ha : 0 < abscissa inv k n J := by linarith only [s.abscissa_min]
  dsimp only
  rw [edgeT_eq s.large,←s.large.recover,seamV,endRadius,inv_div]
  field_simp
  ring


end
end Prism

