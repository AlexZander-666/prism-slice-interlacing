import Prism.FoldValues

/-! Unconditional uniform split theorem for the lattice point numerators. -/
namespace Prism

theorem slow_full : SlowRange := by
  intro k v w h hl hx u hu he hs
  have g : Thin k v.length u := ⟨hl,hx,hu,he,hs⟩
  exact coupling_of_band g h (g.accurate h.positive (.inl rfl))
    (g.accurate h.child_positive (.inr h.length))

theorem linear_interlacing (k : ℕ) (v w : List ℕ) (h : Instance k v w)
    (hn : linearC*k ≤ v.length) :
    ChildFirst (numerator k v) (numerator k w) :=
  linear_of_slow slow_full k v w h hn

theorem linear_uniform : UniformStrict :=
  ⟨linearC, le_trans (by norm_num : 2 ≤ (10:ℕ)^64) linearC_lower,linear_interlacing⟩

theorem ordered_interlacing (k d : ℕ) (a b : List ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hp : ∀ u ∈ a ++ d :: b, 0 < u) (hs : k < (a ++ d :: b).sum)
    (hn : linearC*k ≤ (a ++ d :: b).length) :
    ChildFirst (numerator k (a ++ d :: b)) (numerator k (a ++ (d-1) :: 1 :: b)) :=
  linear_interlacing k _ _ (ordered_split a b hk hd hp hs) hn

/-- Both generating function identities, the degree step and all roots, with
    an explicit integer threshold and no auxiliary estimates as hypotheses. -/
theorem split_certificate (k : ℕ) (v w : List ℕ) (h : Instance k v w)
    (hn : 2^(5*10^39)*k ≤ v.length) :
    Normalized k v ∧ Normalized k w ∧
    deg k w = deg k v + (if k ∣ v.length then 0 else 1) ∧
    ChildFirst (numerator k v) (numerator k w) := by
  rw [← linearC_exp] at hn
  have h2 : 2*k ≤ v.length :=
    (Nat.mul_le_mul_right k ((by norm_num : 2 ≤ (10:ℕ)^64).trans linearC_lower)).trans hn
  exact ⟨normalized h.level h2 h.positive,
    normalized h.level (h2.trans ((Nat.le_succ _).trans_eq h.length.symm)) h.child_positive,
    h.deg_child h2,linear_interlacing k v w h hn⟩

end Prism

