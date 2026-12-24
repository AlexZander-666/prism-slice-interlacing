import Prism.ExplicitFit
open Real

/-! Choose a logarithmically growing smoothing parameter L. -/
namespace Prism
noncomputable section

variable {n k L : ℕ} {x p u : ℝ}

lemma discount_linear (hx : 1 ≤ x) (ht : 1000000*x ≤ p) :
    100*x^3*p*exp (-(p/400)) ≤ 1 :=
  have hp : 1 ≤ p := by linarith only [hx,ht]
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have h1 := pow_le_pow_left₀ (by positivity) ht 3
  have h2 := mul_le_mul_of_nonneg_right h1 hp'
  have h3 := mul_le_mul_of_nonneg_left hp (pow_nonneg hp' 4)
  have h4 := Real.pow_div_factorial_le_exp (p/400) (by positivity) 5
  by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    norm_num [Nat.factorial] at h4
    linarith only [h2,h3,h4,pow_nonneg hp' 4]

lemma free_level_test (hl : 8*k^2 ≤ 2^L) (hk : 0 < k) (ht : L*k ≤ p) :
    8*(k:ℝ)^2*exp (-(p/k)) ≤ 1 :=
  have h1 : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h2 := pow_le_pow_left₀ (by norm_num) h1 L
  have h3 : (L:ℝ) ≤ p/k :=
    (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr ht
  by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    rw [←Real.exp_nat_mul,mul_one] at h2
    exact (by exact_mod_cast hl : 8*(k:ℝ)^2 ≤ 2^L).trans (h2.trans (Real.exp_le_exp.mpr h3))

lemma level_middle_test (hk : 0 < k) (hl : 1000000 ≤ L) (hu : 0 < u)
    (ht : (L:ℝ)*k ≤ budget k n u) : SmallCorrection k n u :=
  have he := mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (1000000:ℝ) ≤ L)
    (Nat.cast_nonneg (α:=ℝ) k)
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx := he.trans ht
  correction_ready hk hu (by linarith only [hh,hx]) (discount_linear hh hx)


lemma explicit_middle {v w : List ℕ} (h : Instance k v w)
    (hl : 1000000 ≤ L) (hc : 8*k^2 ≤ 2^L) (hn : 100 ≤ v.length)
    (hn' : 2*k ≤ v.length) : Middle k (L*k) v w :=
  if he : k=2 then by
    subst k
    exact fun u hu _ _ ↦ by simpa only [Nat.cast_ofNat] using level_two_coupling h hn hu
  else
    have h0 : 0 < k := by have := h.level; omega
    have hk : 3 ≤ k := by have := h.level; omega
    fun u hu hd hu' ↦
      have ht : (L:ℝ)*k ≤ budget k v.length u := by
        rw [budget,le_div_iff₀ (Nat.cast_pos.mpr h0),near,
          mul_min_of_nonneg _ _ (Nat.cast_nonneg _),← Nat.cast_mul]
        exact le_min hd hu'
      comparison_direct h hk hn' hu (level_middle_test h0 hl hu ht)
        (fixed_free hk hu (free_level_test hc h0 ht))

lemma endpoint_size (hk : 2 ≤ k) (hl : 1000000 ≤ L) :
    2*(k:ℝ)*((↑(L*k:ℕ):ℝ)+1) ≤ (↑(4*L*k^2:ℕ):ℝ) ∧
    100 ≤ 4*L*k^2 ∧ k ≤ 4*L*k^2 ∧ L*k+1 ≤ 4*L*k^2 :=
  have h1 := Nat.mul_le_mul_left L hk
  have h2 := Nat.mul_le_mul_right k h1
  have h3 := Nat.mul_le_mul_right k hl
  have h4 : 2*k*(L*k+1) ≤ 4*L*k^2 := by nlinarith only [h2,h3,hk]
  ⟨by exact_mod_cast h4,by nlinarith only [h1,h2,hl],by nlinarith only [h2,h3,hk],
    by nlinarith only [h1,h2,hl]⟩

theorem explicit_sign_list {v w : List ℕ} (h : Instance k v w)
    (hl : 1000000 ≤ L) (hc : 8*k^2 ≤ 2^L) (hn : cutoff k L ≤ v.length) :
    SignList k v w :=
  have hk := h.level
  have h0 : 0 < k := by omega
  have hh := (cutoff_lower hk (by omega : 10 ≤ L)).trans hn
  have ⟨fit,hw⟩ := explicit_fit h0 hh
  have ht := (fit_radius hh).1
  have ⟨h1,h2,h3,h4⟩ := endpoint_size hk hl
  signList_of_middle h (by omega) fit hw (by positivity : 0 < L*k)
    h1 (deg_room hk (by omega)) (explicit_middle h hl hc (by omega) (by omega))

theorem explicit_fixed {v w : List ℕ} (h : Instance k v w)
    (hl : 1000000 ≤ L) (hc : 8*k^2 ≤ 2^L) (hn : cutoff k L ≤ v.length) :
    ChildFirst (numerator k v) (numerator k w) :=
  have hs := explicit_sign_list h hl hc hn
  have hh := (fit_radius ((cutoff_lower h.level (by omega : 10 ≤ L)).trans hn)).1
  have ht := (endpoint_size h.level hl).2.2.1
  marked_interlaces h (by omega) hs

end
end Prism
