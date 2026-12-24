import Prism.FreeSlope
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}


lemma freeStep_min (h : Large k n) (inv : Bool) (j : ℕ) :
    let A := (edgeT inv k n (j+1):ℝ)
    (k:ℝ) * (k*(n-1:ℝ)/((A+k)*(A+n))) ≤
      freeStep inv k n j - freeStep inv k n (j+1) := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (Frame.aspect_of h).large
  let A := (edgeT inv k n (j+1):ℝ)
  let L := (k:ℝ)*(n-1:ℝ)/((A+k)*(A+n))
  change (k:ℝ) * L ≤ _
  rw [freeStep_sum h,freeStep_sum h,←sum_sub_distrib,←nsmul_eq_mul,←card_range k,
    ←sum_const]
  rw [card_range]
  refine sum_le_sum fun i hi ↦ ?_
  have ht : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from mem_range.mp hi)
  have hh : (edgeT inv k n (j+1):ℝ) = edgeT inv k n j + (k:ℝ) := by
    rw [edgeT_succ,Nat.cast_add]
  have he : (edgeT inv k n j:ℝ)+i+1 ≤ A := by unfold A; linarith only [ht,hh]
  rw [show (edgeT inv k n (j+1):ℝ)+i+1 = edgeT inv k n j+(i:ℝ)+1+k by rw [hh]; ring]
  exact partSlope_ge (by linarith only [hn]) (Frame.aspect_of h).positive (by positivity) he

lemma freeStep_anti (h : Large k n) (inv : Bool) :
    Antitone (freeStep inv k n) := by
  apply antitone_nat_of_succ_le
  intro i
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (Frame.aspect_of h).large
  have he : 0 ≤ (n:ℝ)-1 := by linarith
  apply sub_nonneg.mp
  apply le_trans _ (freeStep_min h inv i)
  positivity

lemma Large.size100 (h : Large k n) : 100 ≤ (n:ℝ) := by
  have hh : 100 ≤ n := by have := h.triple; have := h.layer;omega
  exact_mod_cast hh


end
end Prism

