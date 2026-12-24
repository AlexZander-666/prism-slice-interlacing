import Prism.RotSum

open Filter Finset Topology

/-! Resolving a twisted exponential into its residue classes. -/
namespace Prism
noncomputable section

variable {p : ℕ → ℝ} {x y : ℝ} {i j r n k : ℕ}

def sectionExp (k r : ℕ) (y : ℝ) := rotSum (spike k r) y 0

lemma rot_summable (hp : ∀ i, |p i| ≤ 1) (y : ℝ) (i : ℕ) :
    Summable (fun j : ℕ ↦ y^j / j.factorial * p (i+j)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |y|) fun j ↦ by
    simpa only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast] using
      (show |y^j / (j.factorial : ℝ) * p (i+j)| ≤ |y^j / (j.factorial : ℝ)| by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hp _))

lemma section_hasSum (k r : ℕ) (y : ℝ) :
    HasSum (fun j : ℕ ↦ y^j / j.factorial * spike k r j) (sectionExp k r y) := by
  simpa only [sectionExp, rotSum, zero_add] using (rot_summable (spike_le k r) y 0).hasSum

lemma AntiP.iter (hp : AntiP k p) (i j : ℕ) :
    p (i+k*j) = (-1 : ℝ)^j * p i :=
  Nat.rec (motive := fun m ↦ p (i+k*m) = (-1 : ℝ)^m * p i)
    (by simp) (fun m hm ↦ by
      rw [Nat.mul_succ, ← Nat.add_assoc, hp _, hm, pow_succ, mul_neg_one, neg_mul]) j

lemma AntiP.split (hp : AntiP k p) (hk : 0 < k) (i j : ℕ) :
    ∑ l ∈ range k, spike k l j * p (i+l) = p (i+j) :=
  have hl := mem_range.mpr (Nat.mod_lt j hk)
  have he : ∀ l ∈ range k, l ≠ j%k → spike k l j * p (i+l) = 0 :=
    fun _ _ h ↦ by rw [spike, if_neg (Ne.symm h), zero_mul]
  by
    rw [sum_eq_single_of_mem (j%k) hl he, spike, if_pos rfl, ← hp.iter,
      Nat.add_assoc, Nat.mod_add_div]


lemma AntiP.resolve (hp : AntiP k p) (hk : 0 < k) (y : ℝ) (i : ℕ) :
    rotSum p y i = ∑ l ∈ range k, sectionExp k l y * p (i+l) :=
  have hs := hasSum_sum (s := range k)
    (f := fun l (j : ℕ) ↦ y^j / j.factorial * spike k l j * p (i+l))
    (fun l _ ↦ (section_hasSum k l y).mul_right (p (i+l)))
  have he : (fun j : ℕ ↦ y^j / j.factorial * p (i+j)) =
      fun j ↦ ∑ l ∈ range k, y^j / j.factorial * spike k l j * p (i+l) :=
    funext fun j ↦ by simp only [mul_assoc, ← mul_sum, hp.split hk]
  by rw [rotSum, he, hs.tsum_eq]

lemma section_progression (hr : r < k) (y : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ)^j * (y^(k*j+r) / (k*j+r).factorial)) (sectionExp k r y) :=
  have hk : 0 < k := by omega
  let g := fun j ↦ k*j+r
  have hg : Function.Injective g := fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel he)
  have hoff : ∀ i ∉ Set.range g, y^i / i.factorial * spike k r i = 0 :=
    fun i hi ↦
      have hne : i%k ≠ r := fun he ↦ hi ⟨i/k, by simpa only [g, ← he] using Nat.div_add_mod i k⟩
      by rw [spike, if_neg hne, mul_zero]
  have he := (hg.hasSum_iff hoff).mpr (section_hasSum k r y)
  by simpa only [Function.comp_def, g, spike, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    if_true, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero, mul_comm ((-1 : ℝ)^_)]
    using he


lemma AntiP.rotate (hp : AntiP k p) (x : ℝ) : AntiP k (rotSum p x) :=
  fun i ↦ by simp only [rotSum, Nat.add_right_comm i k, hp _, mul_neg, tsum_neg]

lemma anti_sum_shift (f p : ℕ → ℝ) (hk : 0 < k) (hp : AntiP k p) :
    (∑ i ∈ range k, f i * p (1+i)) =
      ∑ i ∈ range k, (if i = 0 then -f (k-1) else f (i-1)) * p i :=
  have he := hp 0
  by
    rw [← Nat.sub_add_cancel hk, sum_range_succ, sum_range_succ' (n := k-1)]
    simp only [Nat.sub_add_cancel hk, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, if_true,
      Nat.add_comm 1, show p k = -p 0 by simpa using he, mul_neg, neg_mul]

end
end Prism

