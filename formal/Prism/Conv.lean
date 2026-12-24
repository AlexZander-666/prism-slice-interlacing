import Prism.Residue

open Finset

/-! Convolution for anti-periodic exponentials. -/
namespace Prism
noncomputable section

variable {p : ℕ → ℝ} {x y : ℝ} {k : ℕ}

lemma diagonal_sum {f : ℕ × ℕ → ℝ} (hs : Summable f) :
    ∑' ij, f ij = ∑' n : ℕ, ∑ ij ∈ antidiagonal n, f ij :=
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hh : Summable (f ∘ e) := e.summable_iff.mpr hs
  (e.tsum_eq f).symm.trans (hh.tsum_sigma.trans (tsum_congr fun n ↦
    (antidiagonal n).tsum_subtype f))

lemma diagonal_exp (x y : ℝ) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, x^ij.1 / ij.1.factorial * (y^ij.2 / ij.2.factorial)) =
      (x+y)^n/n.factorial :=
  have he : ∀ j ∈ range (n+1), x^j / j.factorial * (y^(n-j) / (n-j).factorial) =
      (x^j * y^(n-j) * n.choose j) / n.factorial :=
    fun j hj ↦ by
      rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hj))]
      field_simp
  by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ x^i / i.factorial * (y^j / j.factorial)),
        add_pow, div_eq_mul_inv (∑ _ ∈ _, _), sum_mul]
    exact sum_congr rfl he


lemma summable_pair (hp : ∀ i, |p i| ≤ 1) (x y : ℝ) (i : ℕ) :
    Summable (fun ij : ℕ × ℕ ↦ x^ij.1 / ij.1.factorial * (y^ij.2 / ij.2.factorial) *
      p (i+(ij.1+ij.2))) :=
  have hh := (Real.summable_pow_div_factorial |x|).mul_of_nonneg
    (Real.summable_pow_div_factorial |y|) (fun i ↦ by simp only [Pi.zero_apply]; positivity)
    (fun i ↦ by simp only [Pi.zero_apply]; positivity)
  Summable.of_norm_bounded hh fun ij ↦ by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (hp _)

lemma rotSum_add (hp : ∀ i, |p i| ≤ 1) (x y : ℝ) (i : ℕ) :
    rotSum p (x+y) i = rotSum (rotSum p y) x i :=
  let f := fun ij : ℕ × ℕ ↦ x^ij.1 / ij.1.factorial * (y^ij.2 / ij.2.factorial) *
    p (i+(ij.1+ij.2))
  have hs : Summable f := summable_pair hp x y i
  have he : ∀ n : ℕ, ∑ ij ∈ antidiagonal n, f ij = (x+y)^n / n.factorial * p (i+n) :=
    fun n ↦ by
      rw [← diagonal_exp, sum_mul]
      exact sum_congr rfl fun ij hij ↦ by simp only [f, mem_antidiagonal.mp hij]
  have hsum : ∑' ij, f ij = rotSum p (x+y) i := (diagonal_sum hs).trans (tsum_congr he)
  hsum.symm.trans (hs.tsum_prod.trans (tsum_congr fun j ↦ by
    simp only [rotSum, f, ← tsum_mul_left, mul_assoc, Nat.add_assoc]))


def prevWeight (w : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if i = 0 then -w (k-1) else w (i-1)

/-- Both real convolution identities in G1, at an arbitrary nonzero step. -/
theorem section_convolution (hk : 0 < k) (r : ℕ) (h y : ℝ) :
    let a := rotSum (spike k r) (y-h)
    let w := fun i ↦ sectionExp k i h
    sectionExp k r y = (∑ l ∈ range k, w l * a l) ∧
      rotSum (spike k r) y 1 = ∑ l ∈ range k, prevWeight w k l * a l :=
  have hp := (spike_anti hk r).rotate (y-h)
  have he : ∀ i, rotSum (spike k r) y i =
      ∑ l ∈ range k, sectionExp k l h * rotSum (spike k r) (y-h) (i+l) :=
    fun i ↦ ((congrArg (fun t ↦ rotSum (spike k r) t i) (add_sub_cancel h y).symm).trans
      (rotSum_add (spike_le _ _) h (y-h) i)).trans (hp.resolve hk h i)
  ⟨by simpa only [sectionExp, zero_add] using he 0, (he 1).trans
    (anti_sum_shift (fun l ↦ sectionExp k l h) _ hk hp)⟩

end
end Prism

