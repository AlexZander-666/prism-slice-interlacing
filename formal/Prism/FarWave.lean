import Prism.FarAngle
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma Thin.short_radius (g : Thin k n u) (hl : 0 < l) (hh : k ≤ 2*l) :
    smaller k l u ≤ 4 := by
  have he : (k:ℝ)/l ≤ 2 := (div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr (by exact_mod_cast hh)
  rw [smaller_rpow g.pos]
  apply (rpow_le_rpow g.pos.le g.radius.2.le (by positivity)).trans
  exact (rpow_le_rpow_of_exponent_le (by norm_num) he).trans (by norm_num)

lemma Thin.far_atom (g : Thin k n u) (hs : s ≤ coreH k) (hj : j ≤ s) (hn : n ≤ N)
    (hi : i ∈ Ico (band k) (k-s-band k)) :
    ‖atom k (k-s) N j i u‖ ≤ exp (-(N:ℝ))*‖pole u (π/k)‖^N := by
  have ⟨hh,hl⟩ := g.half hs
  have hp := smaller_pos g.pos k (k-s)
  have hf := far_wave hl (Nat.sub_le k s) hp.le hi
  have hu := g.short_radius hl hh
  have ht : j ≤ N := by have := g.size;omega
  have h1 := (pow_le_pow_left₀ hp.le hu j).trans
    (pow_le_pow_right₀ (by norm_num) ht)
  have he : (4:ℝ)*10^6 ≤ exp (-1)*‖pole u (π/k)‖ := by
    rw [exp_neg,←div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
    linarith only [g.pole_min,exp_one_lt_three]
  rw [atom_abs g.pos,show -(N:ℝ)= N*(-1:ℝ) by ring,exp_nat_mul,←mul_pow]
  apply (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hf _) (by positivity)
    (by positivity)).trans
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

def farMean (k l N j : ℕ) (u : ℝ) :=
  (∑ i ∈ Ico (band k) (l-band k), atom k l N j i u)/l

lemma Thin.far_mean (g : Thin k n u) (hs : s ≤ coreH k) (hj : j ≤ s) (hn : n ≤ N) :
    ‖farMean k (k-s) N j u‖ ≤ exp (-(N:ℝ))*‖pole u (π/k)‖^N := by
  have hh := norm_sum_le_of_le _ (fun i hi ↦ g.far_atom hs hj hn (i:=i) hi)
  have hl : ((#(Ico (band k) (k-s-band k)):ℕ):ℝ) ≤ (↑(k-s:ℕ):ℝ) := by
    rw [Nat.card_Ico];exact_mod_cast (by omega : k-s-band k-band k ≤ k-s)
  rw [farMean,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (g.half hs).2)]
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (mul_comm _ _))


end
end Prism

