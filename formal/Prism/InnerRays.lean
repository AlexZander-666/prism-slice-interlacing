import Prism.Comparison
open Real Finset

/-! Uniform elementary estimate for the nonleading rays at a fixed level. -/
namespace Prism
noncomputable section

variable {k i n : ℕ} {u v θ : ℝ}

lemma triple_gap (g : Sector k θ) (hk : 3 ≤ k) :
    8/(k:ℝ)^2 ≤ Real.cos θ - Real.cos (3*θ) :=
  have hh : θ ≤ π/3 := by
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [g.total,mul_le_mul_of_nonneg_right hk' g.pos.le]
  have hs : 1/2 ≤ Real.cos θ :=
    Real.cos_pi_div_three.symm.trans_le
      (Real.cos_le_cos_of_nonneg_of_le_pi g.pos.le (by linarith [pi_pos]) hh)
  have he : Real.cos θ - Real.cos (3*θ) = 4*Real.cos θ*(Real.sin θ)^2 := by
    rw [Real.cos_three_mul,Real.sin_sq];ring
  have h1 : (2:ℝ)/k ≤ Real.sin θ :=
    (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr (by rw [mul_comm]; exact g.sine_lower)
  have h2 := mul_le_mul hs (pow_le_pow_left₀ (by positivity) h1 2) (sq_nonneg _) g.cos
  by
    rw [he, show 8/(k:ℝ)^2 = 4*(1/2)*((2:ℝ)/k)^2 by rw [div_pow]; ring]
    linarith only [h2]

lemma ray_triple (g : Sector k θ) (hi : i ∈ Ico 1 (k-1)) :
    Real.cos (ray k i) ≤ Real.cos (3*θ) :=
  have h := mem_Ico.mp hi
  have ha : (1:ℝ) ≤ i := by exact_mod_cast h.1
  have hb : (i:ℝ)+2 ≤ k := by exact_mod_cast (show i+2 ≤ k by omega)
  have he : π/k = θ :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (by have := g.level; omega) : (k:ℝ) ≠ 0)).mpr (by rw [mul_comm];exact g.total.symm)
  by
    rw [ray,he]
    exact turn_cos (by have := g.pos; positivity)
      (by linarith only [mul_le_mul_of_nonneg_right ha g.pos.le])
      (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.total])

lemma inner_decay (hk : 3 ≤ k) (hv : 0 < v) (h1 : v ≤ 1) (hi : i ∈ Ico 1 (k-1)) :
    ‖wave k v i‖ ≤ ‖pole v (π/k)‖ * Real.exp (-(v/(k:ℝ)^2)) :=
  have g := sector_level (show 2 ≤ k by omega)
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hx := (triple_gap g hk).trans (sub_le_sub_left (ray_triple g hi) _)
  have ha : 4*v/(k:ℝ)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith only [h1,hk'])
  have hc : 1/2 ≤ cos (π/k) :=
    cos_pi_div_three.symm.trans_le (cos_le_cos_of_nonneg_of_le_pi g.pos.le
      (by linarith only [pi_pos]) (div_le_div_of_nonneg_left pi_pos.le (by norm_num) hk'))
  have h2 := mul_le_mul_of_nonneg_left (dist_le_one hv h1 hc)
    (show 0 ≤ 4*v/(k:ℝ)^2 by positivity)
  have he : (1+4*v/(k:ℝ)^2) * distSq v (π/k) ≤ distSq v (ray k i) := by
    have h3 := mul_le_mul_of_nonneg_left hx hv.le
    rw [show 4*v/(k:ℝ)^2 = 1/2*(v*(8/(k:ℝ)^2)) by ring] at h2 ⊢
    unfold distSq at h2 ⊢
    linarith only [h2,h3,show 0 ≤ v*(8/(k:ℝ)^2) by positivity]
  by
    rw [show v/(k:ℝ)^2 = 4*v/(k:ℝ)^2/4 by ring]
    exact pole_decay (dist_axis (by omega) hv) (by positivity) ha he


def fixedDecay (k n : ℕ) (u : ℝ) := Real.exp (-(budget k n u / k))

lemma inner_all (hk : 3 ≤ k) (hu : 0 < u) (hi : i ∈ Ico 1 (k-1)) :
    ‖wave k u i‖ ≤ ‖pole u (π/k)‖ * Real.exp (-(near u/(k:ℝ)^2)) :=
  (le_total u 1).elim (fun h ↦ by rw [near_left hu h]; exact inner_decay hk hu h hi)
    (fun h ↦
      have he := inner_decay hk (inv_pos.mpr hu) ((inv_le_one₀ hu).mpr h) hi
      by
        rw [wave,pole_reflect hu,pole_reflect hu,mul_assoc] at he
        rw [near_right hu h]
        exact le_of_mul_le_mul_left he hu)

lemma inner_power (hk : 3 ≤ k) (hu : 0 < u) (hi : i ∈ Ico 1 (k-1)) (n : ℕ) :
    ‖wave k u i ^ n‖ ≤ ‖pole u (π/k)‖ ^ n * fixedDecay k n u :=
  have he := pow_le_pow_left₀ (norm_nonneg _) (inner_all hk hu hi) n
  by
    rw [mul_pow, ← Real.exp_nat_mul,
      show (n:ℝ)*(-(near u/(k:ℝ)^2)) = -(budget k n u/k) by unfold budget; ring] at he
    rw [norm_pow]
    exact he

lemma inner_price (hk : 3 ≤ k) (hu : 0 < u) (hi : i ∈ Ico 1 (k-1)) :
    ‖wave k u i - (pole u (π/k)).re‖ ≤ 2*k*(pole u (π/k)).im :=
  have he := (inner_all hk hu hi).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (near_pos hu).le (sq_nonneg _)))))
  (sector_level (by omega : 2 ≤ k)).shared hu hu (fun _ ↦ le_rfl) (β := ray k i) he

end
end Prism
