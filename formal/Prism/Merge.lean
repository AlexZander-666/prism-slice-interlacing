import Prism.ExplicitMiddle

/-! A parameterized effective finite range, and the sole outstanding
    large-layer hypothesis of the target theorem. -/
namespace Prism

variable {k K q L n : ℕ}

lemma binary_digits (h : k ≤ 10^q) (he : 3+8*q ≤ L) : 8*k^2 ≤ 2^L :=
  have h1 : k ≤ (2^4)^q := h.trans (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) q)
  have h2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 2)
  have h3 : 8*((2^4)^q)^2 = 2^(3+8*q) := by
    rw [←pow_mul,←pow_mul,pow_add,show 4*(q*2)=8*q by ring]
    rfl
  (h2.trans_eq h3).trans (Nat.pow_le_pow_right (by decide) he)

lemma cutoff_mono (h : k ≤ K) (L : ℕ) : cutoff k L ≤ cutoff K L :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem bounded_covers (hk : 2 ≤ k) (hk' : k ≤ K)
    (hl : 1000000 ≤ L) (hb : 8*K^2 ≤ 2^L) : Covers k (cutoff K L) :=
  fun _ _ h hn ↦ explicit_sign_list h hl
    ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hk' 2)).trans hb)
    ((cutoff_mono hk' L).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans hn))

theorem uniform_effective (hK : 2 ≤ K) (hl : 1000000 ≤ L) (hb : 8*K^2 ≤ 2^L)
    (hj : ∀ k, K ≤ k → Covers k (cutoff K L)) :
    ∀ (k : ℕ) (v w : List ℕ), Instance k v w →
      cutoff K L * k ≤ v.length → ChildFirst (numerator k v) (numerator k w) :=
  have h1 : 2 ≤ cutoff K L :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 0 < 50*L*K^2 by positivity)
  fun k v w h hn ↦ marked_interlaces h ((Nat.mul_le_mul_right k h1).trans hn)
    ((le_total k K).elim (fun h' ↦ bounded_covers h.level h' hl hb v w h hn)
      (fun h' ↦ hj k h' v w h hn))

end Prism
