import Prism.Residue
open Finset Filter Topology

/-! Uniform ratio bounds for the small step h = 1/8. -/
namespace Prism
noncomputable section

variable {k i : ℕ} {y : ℝ}

def tiny (k : ℕ) : ℝ := ((8:ℝ)*k)⁻¹^k
def smallTerm (i : ℕ) : ℝ := (1/8 : ℝ)^i / i.factorial
def shortW (k i : ℕ) : ℝ := sectionExp k i (1/8)

lemma smallTerm_pos (i : ℕ) : 0 < smallTerm i := by
  unfold smallTerm
  positivity

lemma smallTerm_succ (i : ℕ) : 8 * ((i : ℝ)+1) * smallTerm (i+1) = smallTerm i := by
  rw [smallTerm, smallTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma smallTerm_decay (i : ℕ) : 8 * smallTerm (i+1) ≤ smallTerm i :=
  (mul_le_mul_of_nonneg_right (show 8 ≤ 8*((i : ℝ)+1) by
    linarith [Nat.cast_nonneg (α := ℝ) i]) (smallTerm_pos _).le).trans_eq (smallTerm_succ i)

lemma smallTerm_anti : Antitone smallTerm :=
  antitone_nat_of_succ_le fun i ↦ by linarith [smallTerm_decay i, smallTerm_pos (i+1)]

lemma section_bounds (hk : 2 ≤ k) (hi : i < k) :
    smallTerm i - smallTerm (i+2) ≤ shortW k i ∧ shortW k i ≤ smallTerm i :=
  let f := fun j ↦ smallTerm (k*j+i)
  have hm : Antitone f :=
    fun _ _ h ↦ smallTerm_anti (Nat.add_le_add_right (Nat.mul_le_mul_left k h) i)
  have hp : Tendsto (fun n ↦ ∑ j ∈ range n, (-1 : ℝ)^j * f j) atTop (𝓝 (shortW k i)) :=
    (section_progression hi (1/8)).tendsto_sum_nat
  have hl := hm.alternating_series_le_tendsto hp 1
  have hu := hm.tendsto_le_alternating_series hp 0
  have he := smallTerm_anti (show i+2 ≤ k+i by omega)
  by
    norm_num [f, sum_range_succ] at hl hu
    exact ⟨by linarith only [he, hl], hu⟩


lemma shortW_lower (hk : 2 ≤ k) (hi : i < k) : smallTerm (i+1) ≤ shortW k i :=
  have he := smallTerm_anti (show i+1 ≤ i+2 by omega)
  by linarith only [(section_bounds hk hi).1, smallTerm_decay i, smallTerm_pos (i+1), he]

lemma shortW_pos (hk : 2 ≤ k) (hi : i < k) : 0 < shortW k i :=
  (smallTerm_pos _).trans_le (shortW_lower hk hi)

lemma shortW_le (hk : 2 ≤ k) (hi : i < k) : shortW k i ≤ 1 :=
  ((section_bounds hk hi).2.trans (smallTerm_anti (Nat.zero_le i))).trans_eq (by
    simp [smallTerm])

lemma tiny_pos (hk : 2 ≤ k) : 0 < tiny k := by
  have h : 0 < k := by omega
  unfold tiny
  positivity

lemma tiny_le_term (_hk : 2 ≤ k) : tiny k ≤ smallTerm k :=
  have h : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have he : tiny k = (1/8 : ℝ)^k / (k : ℝ)^k := by
    rw [tiny, inv_pow, mul_pow, div_pow, one_pow, div_div, one_div]
  he.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity) h)

lemma shortW_tiny (hk : 2 ≤ k) (hi : i < k) : tiny k ≤ shortW k i :=
  (tiny_le_term hk).trans ((smallTerm_anti hi).trans (shortW_lower hk hi))


/-- A slack version of the quantitative d-ratio bounds. -/
lemma shortW_ratio (hk : 2 ≤ k) (hi : i+1 < k) :
    8*((i : ℝ)+1)-1 ≤ shortW k i / shortW k (i+1) ∧
    shortW k i / shortW k (i+1) ≤ 8*((i : ℝ)+1)+1 :=
  have hs := shortW_pos hk hi
  have h0 := section_bounds hk (show i < k by omega)
  have h1 := section_bounds hk hi
  have hlo : smallTerm (i+2) ≤ shortW k (i+1) := shortW_lower hk hi
  have hr := smallTerm_succ i
  have ht : 8*((i : ℝ)+1)*smallTerm (i+3) ≤ smallTerm (i+2) :=
    have he : 8*((i : ℝ)+1) ≤ 8*((↑(i+2 : ℕ) : ℝ)+1) := by push_cast; linarith
    (mul_le_mul_of_nonneg_right he (smallTerm_pos _).le).trans_eq (smallTerm_succ (i+2))
  have hg : 0 ≤ 8*((i : ℝ)+1) := by positivity
  ⟨(le_div_iff₀ hs).mpr (by
    linarith only [hr, h0.1, hlo, mul_le_mul_of_nonneg_left h1.2 hg]),
    (div_le_iff₀ hs).mpr (by
      linarith only [h0.2, hr, hlo, ht, mul_le_mul_of_nonneg_left h1.1 hg])⟩


lemma tiny_bound (hk : 2 ≤ k) : 8*(k : ℝ) * tiny k ≤ 1 :=
  have hm := mul_le_mul_of_nonneg_left (tiny_le_term hk) (show (0:ℝ) ≤ 8*k by positivity)
  have he : 8*(k : ℝ)*smallTerm k = smallTerm (k-1) := by
    simpa only [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      smallTerm_succ (k-1)
  (hm.trans_eq he).trans ((smallTerm_anti (Nat.zero_le _)).trans_eq (by simp [smallTerm]))

lemma tiny_small (hk : 2 ≤ k) : tiny k ≤ 1/16 :=
  have hl : (2 : ℝ) ≤ k := by exact_mod_cast hk
  by linarith only [tiny_bound hk, mul_le_mul_of_nonneg_right hl (tiny_pos hk).le]

lemma shortW_initial (hk : 2 ≤ k) : 7/8 ≤ shortW k 0 :=
  have hu : smallTerm (0+2) ≤ 1/8 :=
    (smallTerm_anti (show 1 ≤ 0+2 by decide)).trans_eq (by simp [smallTerm])
  have h0 : smallTerm 0 = 1 := by simp [smallTerm]
  by linarith only [hu, h0, (section_bounds hk (show 0 < k by omega)).1]

end
end Prism

