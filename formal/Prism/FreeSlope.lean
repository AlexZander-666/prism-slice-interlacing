import Prism.SlopeAccuracy
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

variable {u N K : ℝ}

def partSlope (N u : ℝ) := log ((u+N-1)/u)

lemma freeStep_sum (h : Large k n) (inv : Bool) (j : ℕ) :
    freeStep inv k n j =
      ∑ i ∈ range k, partSlope n ((edgeT inv k n j:ℝ)+i+1) := by
  have hn : 0 < n := by have := (Frame.aspect_of h).large;omega
  have hh := sum_range_sub (fun i ↦ log (uncapped n (edgeT inv k n j+i))) k
  rw [freeStep,freeL,freeL,edgeT_succ]
  simp only [Nat.add_zero] at hh
  apply hh.symm.trans
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.add_assoc,uncapped_log_step hn,partSlope,Nat.cast_add,
    show (edgeT inv k n j:ℝ)+i+1+n-1 = (edgeT inv k n j:ℝ)+i+n by ring]

lemma partSlope_decr (hn : 1 ≤ N) (hk : 0 < K) (hu : 0 < u) :
    K*(N-1)/((u+K)*(u+N-1)) ≤ partSlope N u - partSlope N (u+K) := by
  have h1 : 0 < u+N-1 := by linarith
  have h2 : 0 < u+K+N-1 := by linarith
  have h3 : 0 < (u+N-1)/u := by positivity
  have h4 : 0 < (u+K+N-1)/(u+K) := by positivity
  have ht := log_le_sub_one_of_pos (div_pos h4 h3)
  rw [log_div h4.ne' h3.ne'] at ht
  have he : (u+K+N-1)/(u+K) / ((u+N-1)/u) - 1 =
      -(K*(N-1)/((u+K)*(u+N-1))) := by
    field_simp
    ring
  rw [he] at ht
  unfold partSlope
  linarith only [ht]

lemma partSlope_ge (hn : 1 ≤ N) (hk : 0 < K) (hu : 0 < u) (ha : u ≤ a) :
    K*(N-1)/((a+K)*(a+N)) ≤ partSlope N u - partSlope N (u+K) :=
  have h1 : 0 < u+N-1 := by linarith
  have h2 : 0 < a := hu.trans_le ha
  (div_le_div_of_nonneg_left (mul_nonneg hk.le (sub_nonneg.mpr hn)) (by positivity)
    (mul_le_mul (add_le_add_left ha _) (by linarith only [ha] : u+N-1 ≤ a+N)
      h1.le (by positivity))).trans (partSlope_decr hn hk hu)


end
end Prism

