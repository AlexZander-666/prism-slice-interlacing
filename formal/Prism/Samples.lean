import Prism.Marked
import Prism.Cells

/-! Alternating signs at cut radii. -/

open Finset
namespace Prism

variable {A : ℕ → ℝ} {s : ℝ} {j k : ℕ} {c : List ℕ}

lemma peak_positive (ha : ∀ i, 0 < A i) (hp : Peak A s j)
    (hs : Summable (oriented A s j)) : 0 < ∑' i, oriented A s j i :=
  have hw : 0 < weight A s j := mul_pos (ha j) (pow_pos hp.positive j)
  have hnn := fun i ↦ (ha i).le
  have hr : ∀ i, |oriented A s j (i+(j+1))| ≤ weight A s j*(1/20)*(1/20)^i :=
    fun i ↦ by
      simpa only [oriented_abs hnn hp.positive.le,
        show i+(j+1) = j+(i+1) by omega, pow_succ', mul_assoc] using hp.up i
  have hl : ∀ i < j, |oriented A s j (j-1-i)| ≤ weight A s j*(1/20)*(1/20)^i :=
    fun i hi ↦ by
      simpa only [oriented_abs hnn hp.positive.le, pow_succ', mul_assoc] using hp.down i hi
  have h1 := geo_tail (u := fun i ↦ oriented A s j (i+(j+1))) (by norm_num) (by norm_num) hr
  have h2 := geo_head (by norm_num) (by norm_num) hw.le hl
  by
    rw [← hs.sum_add_tsum_nat_add (j+1), sum_range_succ, oriented_self]
    linarith only [hw, (abs_le.mp h1).1, (abs_le.mp h2).1]


lemma sample_sign (inv : Bool) (hk : 2 ≤ k) (hn : 2*k ≤ c.length)
    (hc : ∀ d ∈ c, 0 < d) (hs : s < 1) (hp : Peak (edgeCount inv k c.length c) s j) :
    0 < (-1 : ℝ)^(j+edgeExponent inv k c.length c) *
      (numerator k c).eval (edgePoint inv s) :=
  have he := edge_value inv hk hn hc hp.positive hs le_rfl
  he.oriented_positive (peak_positive (edge_count_pos inv hk hn hc) hp
    (he.oriented_sum j).summable)


lemma sample_left (hk : 2 ≤ k) (hn : 2*k ≤ c.length)
    (hc : ∀ d ∈ c, 0 < d) (hs : s < 1) (hp : Peak (edgeCount false k c.length c) s j) :
    0 < (-1 : ℝ)^j * (numerator k c).eval (-s) :=
  sample_sign false hk hn hc hs hp

lemma sample_right (hk : 2 ≤ k) (hn : 2*k ≤ c.length)
    (hc : ∀ d ∈ c, 0 < d) (hs : s < 1) (hp : Peak (edgeCount true k c.length c) s j)
    (hj : j ≤ deg k c) :
    0 < (-1 : ℝ)^(deg k c - j) * (numerator k c).eval (-s)⁻¹ :=
  have hd : j+deg k c = deg k c-j+2*j := by omega
  have he : edgeExponent true k c.length c = deg k c := rfl
  by simpa only [he, parity_shift hd, edgePoint, if_true] using sample_sign true hk hn hc hs hp

end Prism

