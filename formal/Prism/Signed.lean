import Prism.EulerSeries

/-! Signed label sums, via an exact Euler derivative identity. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section

variable {E : Type*} [AddCommMonoid E]
variable {z : E} {v w : List ℕ} {c : ℕ}
variable (f : E → ℂ) (a : ℕ → E)

def zed : List ℕ → E → ℂ⟦X⟧
  | [], z => C (Complex.exp (f z))
  | c :: v, z => zed v z - X^c * zed v (z+a c)

lemma zed_perm (hp : v.Perm w) : ∀ z, zed f a v z = zed f a w z := by
  induction hp with
  | nil => exact fun _ ↦ rfl
  | cons _ _ ih => intro z; rw [zed,zed,ih,ih]
  | swap c d _ =>
    intro z
    simp only [zed]
    rw [add_right_comm z (a d) (a c)]
    ring
  | trans _ _ ih jh => exact fun z ↦ (ih z).trans (jh z)

lemma zed_constant (hv : ∀ d ∈ v, 0 < d) (z : E) :
    constantCoeff (zed f a v z) = Complex.exp (f z) := by
  induction v with
  | nil => simp [zed]
  | cons c v ih =>
    have hc := hv c List.mem_cons_self
    rw [zed,map_sub,map_mul,map_pow,constantCoeff_X,zero_pow hc.ne',zero_mul,sub_zero]
    exact ih fun d hd ↦ hv d (List.mem_cons_of_mem _ hd)

lemma zed_unit (hv : ∀ d ∈ v, 0 < d) (z : E) :
    constantCoeff (zed f a v z) ≠ 0 := by rw [zed_constant f a hv]; exact Complex.exp_ne_zero _

lemma zed_erase (hc : c ∈ v) (z : E) :
    zed f a v z = zed f a (v.erase c) z - X^c * zed f a (v.erase c) (z+a c) :=
  (zed_perm f a (List.perm_cons_erase hc) z).trans (by rw [zed])

lemma zed_tail (hc : c ∈ v) (d : ℕ) (z : E) :
    zed f a ((d :: v).erase c) z =
      zed f a (v.erase c) z - X^d * zed f a (v.erase c) (z+a d) := by
  by_cases h : d = c
  · subst d
    rw [List.erase_cons_head]
    exact zed_erase f a hc z
  · rw [List.erase_cons_tail (by simpa using h),zed]

end
end Prism

