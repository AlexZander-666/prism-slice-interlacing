import Prism.ThinScale
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

def wavTerm (k : ℕ) (u : ℝ) (v : List ℕ) (p : ℕ) :=
  wave k u p ^ v.length * transfer k v (center u) (rayB k u p)

def wavDiff (k : ℕ) (u : ℝ) (v w : List ℕ) (p : ℕ) :=
  wavTerm k u w p - (pole u (π/k)).re * wavTerm k u v p

def waveSum (k : ℕ) (u : ℝ) (v : List ℕ) := ∑ i ∈ range (band k), wavTerm k u v i

lemma wavDiff_eq (h : Instance k v w) (u : ℝ) (p : ℕ) :
    wavDiff k u v w p = wave k u p ^ v.length *
      (transfer k w (center u) (rayB k u p)*wave k u p -
        (pole u (π/k)).re * transfer k v (center u) (rayB k u p)) := by
  rw [wavDiff,wavTerm,wavTerm,h.length,pow_succ]
  ring

lemma Thin.collect (g : Thin k n u) {f : ℕ → ℂ} (hb : 0 ≤ B)
    (h0 : ‖f 0 - z‖ ≤ B*‖pole u (π/k)‖^n/1000)
    (hi : ∀ i ∈ Ico 1 (band k), ‖f i‖ ≤
       11/10 * oddR i * allowance (oddR i) * B * ‖wave k u i‖^n) :
    ‖(∑ i ∈ range (band k), f i) - z‖ ≤ B*‖pole u (π/k)‖^n/8 := by
  have hp := pow_nonneg (norm_nonneg (pole u (π/k))) n
  have he : ‖∑ i ∈ Ico 1 (band k), f i‖ ≤ 11/100 * (B*‖pole u (π/k)‖^n) := by
    have hh : ∀ i ∈ Ico 1 (band k), ‖f i‖ ≤
        rayPart i * (11/100 * (B*‖pole u (π/k)‖^n)) := by
      intro i hi'
      linarith only [hi i hi',mul_le_mul_of_nonneg_left (g.ray_paid hi') hb]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum hh).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) (rayPart_sum g.band_pos)
  rw [←sum_range_add_sum_Ico _ (show 1 ≤ band k from g.band_pos),sum_range_one,
    add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith only [he,h0,mul_nonneg hb hp])

lemma Thin.first_sum (g : Thin k v.length u) (h : Instance k v w) :
    ‖waveSum k u v - pole u (π/k)^v.length‖ ≤ ‖pole u (π/k)‖^v.length/8 := by
  rw [←one_mul (‖pole u (π/k)‖^v.length)]
  apply g.collect zero_le_one
  · have hh := (g.transfer h g.band_pos).main (by norm_num [oddR])
    rw [wavTerm,wave_start,←mul_sub_one,norm_mul,norm_pow]
    linarith only [mul_le_mul_of_nonneg_left hh
      (pow_nonneg (norm_nonneg (pole u (π/k))) v.length),
      pow_nonneg (norm_nonneg (pole u (π/k))) v.length]
  · intro i hi
    rw [wavTerm,norm_mul,norm_pow,mul_comm]
    have hr := (g.transfer h (mem_Ico.mp hi).2).bound
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have he := mul_le_mul_of_nonneg_right (oddR_pos i) (show 0 ≤ allowance (oddR i) from (exp_pos _).le)
    linarith only [hr,he,norm_nonneg (Prism.transfer k v (center u) (rayB k u i))]


end
end Prism

