import Prism.Discount
import Prism.LevelTwo
open Real

/-! Each fixed layer, with no analytic assumptions left. -/
namespace Prism

variable {k : ℕ}

theorem fixed_middle_all (hk : 2 ≤ k) : FixedMiddle k :=
  if he : k=2 then he.symm ▸ fixed_two else fixed_large_middle (by omega)

theorem fixed_covers (hk : 2 ≤ k) : ∃ B, Covers k B :=
  (fixed_middle_all hk).covers hk

theorem fixed_interlacing (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ v w : List ℕ, Instance k v w → N ≤ v.length →
      ChildFirst (numerator k v) (numerator k w) :=
  let ⟨B,hb⟩ := fixed_covers hk
  ⟨max (2*k) (B*k), fun v w h hn ↦ marked_interlaces h ((le_max_left _ _).trans hn)
    (hb v w h ((le_max_right _ _).trans hn))⟩

/-- The fixed-layer alternative has now been discharged. -/
theorem uniform_from_joint (K X : ℕ) (hbig : ∀ k, K ≤ k → Covers k X) :
    UniformStrict :=
  uniform_from_two_ranges K X hbig (fun _ hk _ ↦ fixed_covers hk)

end Prism
