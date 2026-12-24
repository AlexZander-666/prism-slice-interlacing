import Prism.Ratio

open Polynomial

/-! Composable stretches of ordered, signed parent roots. -/
namespace Prism

variable {v w : List ℕ} {k i j l m h : ℕ} {a b c : ℝ}

structure Cell (k : ℕ) (v w : List ℕ) (i : ℕ) (a b : ℝ) : Prop where
  ordered : b < a
  root : ∃ t ∈ Set.Ioo b a, (numerator k v).eval t = 0 ∧
    0 < (-1 : ℝ)^(i+1) * (numerator k w).eval t

lemma cell_of_signs (hab : b < a)
    (ha : 0 < (-1 : ℝ)^i * (numerator k v).eval a)
    (hb : 0 < (-1 : ℝ)^(i+1) * (numerator k v).eval b)
    (hg : ∀ t ∈ Set.Ioo b a, (numerator k v).eval t = 0 →
      0 < (-1 : ℝ)^(i+1) * (numerator k w).eval t) :
    Cell k v w i a b :=
  let ⟨t, ht, hz⟩ := gap_zero hab hb ha
  ⟨hab, t, ht, hz, hg t ht hz⟩

def Span (k : ℕ) (v w : List ℕ) (l h : ℕ) (a b : ℝ) : Prop :=
  ∃ cut : ℕ → ℝ, cut l = a ∧ cut h = b ∧
    ∀ i, l ≤ i → i < h → Cell k v w i (cut i) (cut (i+1))

lemma Span.join (hl : l ≤ m) (hu : m ≤ h)
    (s : Span k v w l m a b) (t : Span k v w m h b c) :
    Span k v w l h a c :=
  let ⟨x, hx, he, hs⟩ := s
  let ⟨y, hy, hf, ht⟩ := t
  let z := fun i ↦ if i ≤ m then x i else y i
  have h1 : ∀ i, i ≤ m → z i = x i := fun _ hi ↦ if_pos hi
  have h2 : ∀ i, m ≤ i → z i = y i :=
    fun i hi ↦ hi.eq_or_lt.elim (fun e ↦ e ▸ (h1 m le_rfl).trans (he.trans hy.symm))
      fun e ↦ if_neg (not_le.mpr e)
  ⟨z, (h1 l hl).trans hx, (h2 h hu).trans hf, fun i hi hj ↦
    if h' : i < m then by rw [h1 i h'.le, h1 _ h']; exact hs i hi h'
    else by
      have h' := le_of_not_gt h'
      rw [h2 i h', h2 _ (h'.trans (Nat.le_succ _))]
      exact ht i h' hj⟩


lemma Span.signList (s : Span k v w 0 (deg k v) 0 b) : SignList k v w :=
  let ⟨c, hc, _, hs⟩ := s
  let r := fun i ↦ if hi : i < deg k v then (hs i (Nat.zero_le _) hi).root.choose else 0
  let p := Nat.rec (motive := fun _ ↦ ℝ) 0 (fun i _ ↦ r i)
  have hp : ∀ i < deg k v, p (i+1) ∈ Set.Ioo (c (i+1)) (c i) ∧
      (numerator k v).eval (p (i+1)) = 0 ∧
        0 < (-1 : ℝ)^(i+1) * (numerator k w).eval (p (i+1)) :=
    fun i hi ↦ by
      simpa only [p, r, dif_pos hi] using (hs i (Nat.zero_le _) hi).root.choose_spec
  have hn : ∀ i < deg k v, p (i+1) < p i
    | 0, hi => (hp 0 hi).1.2.trans_eq hc
    | i+1, hi => (hp _ hi).1.2.trans (hp _ (Nat.lt_of_succ_lt hi)).1.1
  ⟨p, rfl, strictAntiOn_Iic_of_succ_lt hn, fun
    | 0, hi, _ => (Nat.lt_irrefl 0 hi).elim
    | i+1, _, hi => (hp i hi).2⟩

/-- Common endpoint data, expressed before the conversion to peak dominance. -/
structure EdgeData (inv : Bool) (k : ℕ) (v w : List ℕ) (J : ℕ) (r T : ℕ → ℝ) : Prop where
  radii : Radii (edgeCount inv k v.length v) J r
  tilted : TiltedRatio (ratio inv k v w) T J ((v.length : ℝ)/k)

end Prism

