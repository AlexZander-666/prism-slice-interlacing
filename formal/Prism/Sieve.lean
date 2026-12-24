import Prism.Digit
import Mathlib.RingTheory.RootsOfUnity.Complex
open Finset Complex

/-! A rational filter, derived using only finite geometric series. -/
namespace Prism
noncomputable section

variable {l j n : ℕ} {z ζ t : ℂ} {f : ℤ → ℝ} {A : ℕ → ℂ}

lemma primitive_vanish (hζ : IsPrimitiveRoot ζ l) (hn : ¬ l ∣ n) :
    ∑ i ∈ range l, (ζ^n)^i = 0 :=
  have he := (geom_sum_mul (ζ^n) l).trans
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow, sub_self] : (ζ^n)^l - 1 = 0)
  (mul_eq_zero.mp he).resolve_right
    (sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd n).mp hn))

def filtered (l : ℕ) (z ζ : ℂ) (f : ℤ → ℝ) (n : ℕ) : ℂ :=
  (∑ i ∈ range l, zTerms f (z * ζ^i) n) / l

lemma filtered_out (hζ : IsPrimitiveRoot ζ l) (hn : ¬ l ∣ n) :
    filtered l z ζ f n = 0 := by
  simp only [filtered, zTerms, mul_pow, pow_right_comm ζ _ n, ← mul_sum,
    primitive_vanish hζ hn, mul_zero, zero_div]

lemma filtered_in (hζ : IsPrimitiveRoot ζ l) (hl : 0 < l) (hz : z^l = t) (m : ℕ) :
    filtered l z ζ f (m*l) = zTerms (fun a ↦ f (a*l)) t m :=
  have hl' : (l:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have he : ∀ i : ℕ, (z*ζ^i)^(m*l) = t^m := fun i ↦ by
    rw [mul_comm m l, pow_mul, mul_pow, hz, pow_right_comm, hζ.pow_eq_one, one_pow, mul_one]
  by simp only [filtered, zTerms, he, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_mul, mul_div_cancel_left₀ _ hl']


lemma sieve_sum (hζ : IsPrimitiveRoot ζ l) (hl : 0 < l) (hz : z^l = t)
    (ha : ∀ i ∈ range l, HasSum (zTerms f (z * ζ^i)) (A i)) :
    HasSum (zTerms (fun a ↦ f (a*l)) t) ((∑ i ∈ range l, A i) / l) :=
  let g : ℕ → ℕ := fun m ↦ m*l
  have hg : Function.Injective g := fun _ _ hh ↦ Nat.eq_of_mul_eq_mul_right hl hh
  have hoff : ∀ m ∉ Set.range g, filtered l z ζ f m = 0 := fun _ hm ↦
    filtered_out hζ (fun hd ↦
      let ⟨a,he⟩ := hd
      hm ⟨a, (mul_comm a l).trans he.symm⟩)
  ((hg.hasSum_iff hoff).mpr ((hasSum_sum ha).div_const (l:ℂ))).congr_fun
    (fun m ↦ (filtered_in hζ hl hz m).symm)

/-- The l-th trace corresponding to one inclusion-exclusion label. -/
def component (l n j : ℕ) (z ζ : ℂ) : ℂ :=
  (∑ i ∈ range l, (z*ζ^i)^j * (1-z*ζ^i)⁻¹^n) / l

lemma trace_sum (hζ : IsPrimitiveRoot ζ l) (hl : 0 < l) (hz : z^l = t)
    (ht : t ≠ 1) (n j : ℕ) :
    HasSum (zTerms (back n (fun m ↦ mixed 0 1 [] n (m*l-j))) t)
      (component l n j z ζ * (1-t)^n) :=
  have he : ∀ i : ℕ, (z*ζ^i)^l = t := fun i ↦ by
    rw [mul_pow, hz, pow_right_comm, hζ.pow_eq_one, one_pow, mul_one]
  have hf : ∀ i ∈ range l, HasSum (zTerms (fun a ↦ digit l n (a-j)) (z*ζ^i))
      ((z*ζ^i)^j * (1-z*ζ^i)⁻¹^n * (1-t)^n) := fun i _ ↦
    have hn : z*ζ^i ≠ 1 := fun h ↦ ht (by rw [← he i,h,one_pow])
    by simpa only [he i] using digit_lift hl n j _ hn
  have hb : back n (fun m ↦ mixed 0 1 [] n (m*l-j)) = fun a ↦ digit l n (a*l-j) :=
    funext (fun a ↦ cap_back hl j n 0 a)
  by
    rw [hb, component, div_mul_eq_mul_div, sum_mul]
    exact sieve_sum (f := fun a ↦ digit l n (a-j))
      (A := fun i ↦ (z*ζ^i)^j * (1-z*ζ^i)⁻¹^n * (1-t)^n) hζ hl hz hf

end
end Prism
