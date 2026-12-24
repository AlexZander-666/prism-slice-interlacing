import Prism.FixedRoot

open Polynomial Real

/-! Put the fixed-layer witnesses into the same physical root order as the
    large-layer endpoints. -/
namespace Prism
noncomputable section

variable {v w : List ℕ} {n k j J : ℕ} {a b θ Y : ℝ}

lemma fixed_left_lt (hk : 2 ≤ k) (hn : 0 < n) (ha : 0 < a) (h : a < b) :
    fixedPoint false k n b < fixedPoint false k n a :=
  neg_lt_neg (pow_lt_pow_left₀ (div_lt_div_of_pos_right h (Nat.cast_pos.mpr hn))
    (div_nonneg ha.le (Nat.cast_nonneg n)) (by omega))

lemma fixed_right_lt (hk : 2 ≤ k) (hn : 0 < n) (ha : 0 < a) (h : a < b) :
    fixedPoint true k n a < fixedPoint true k n b :=
  have hp := pow_pos (div_pos ha (Nat.cast_pos (α := ℝ) |>.mpr hn)) k
  have hu : (a/n)^k < (b/n)^k := neg_lt_neg_iff.mp (fixed_left_lt hk hn ha h)
  by simpa only [fixedPoint, edgePoint, if_true, inv_neg] using neg_lt_neg (inv_strictAnti₀ hp hu)

def fixedCut (inv : Bool) (k n : ℕ) (θ : ℝ) (j : ℕ) :=
  fixedPoint inv k n (edgeY inv k n θ j)

lemma Sector.edge_pos (g : Sector k θ) (inv : Bool) (n j : ℕ) :
    0 < edgeY inv k n θ j :=
  (by norm_num : (0:ℝ) < 1/8).trans_le (g.phaseY_bound _ _)

lemma Sector.edge_strict (g : Sector k θ) (inv : Bool) (n : ℕ) :
    StrictMono (edgeY inv k n θ) := g.phaseY_strict _


lemma fixed_left_cell (h : Instance k v w) (hn : 3*k ≤ v.length)
    (g : Sector k θ) (fit : Fit v.length k Y) (hu : edgeY false k v.length θ (j+1) ≤ Y) :
    Cell k v w j (fixedCut false k v.length θ j) (fixedCut false k v.length θ (j+1)) :=
  let ⟨y,hy,hp,hq⟩ := fixed_witness h hn g fit hu
  have h1 := g.edge_pos false v.length j
  have h2 := fixed_left_lt g.level fit.length h1 hy.1
  have h3 := fixed_left_lt g.level fit.length (h1.trans hy.1) hy.2
  ⟨h3.trans h2, y |> fixedPoint false k v.length, ⟨h3,h2⟩, hp, hq⟩

lemma fixed_right_cell (h : Instance k v w) (hn : 3*k ≤ v.length)
    (g : Sector k θ) (fit : Fit v.length k Y) (hu : edgeY true k v.length θ (j+1) ≤ Y)
    (hj : j < deg k v) :
    Cell k v w (deg k v-(j+1)) (fixedCut true k v.length θ (j+1)) (fixedCut true k v.length θ j) :=
  let ⟨y,hy,hp,hq⟩ := fixed_witness h hn g fit hu
  have h1 := g.edge_pos true v.length j
  have h2 := fixed_right_lt g.level fit.length h1 hy.1
  have h3 := fixed_right_lt g.level fit.length (h1.trans hy.1) hy.2
  have ha := (codegree_bounds h.level (by omega : 2*k ≤ v.length)).2.1
  have hd : j+1+edgeExponent true k v.length w = deg k v-(j+1)+1 + 2*(j+1) := by
    simp only [edgeExponent, if_true, h.length, deg] at *
    omega
  ⟨h2.trans h3, fixedPoint true k v.length y, ⟨h2,h3⟩, hp,
    by simpa only [parity_shift hd] using hq⟩


lemma fixed_left_span (h : Instance k v w) (hn : 3*k ≤ v.length)
    (g : Sector k θ) (fit : Fit v.length k Y) (hu : edgeY false k v.length θ J ≤ Y)
    (hj : 0 < J) :
    Span k v w 0 J 0 (fixedCut false k v.length θ J) :=
  let c := fixedCut false k v.length θ
  have hl : c 0 ≤ 0 :=
    neg_nonpos.mpr (pow_nonneg (div_nonneg (g.edge_pos false v.length 0).le
      (Nat.cast_nonneg v.length)) k)
  let x := fun i ↦ if i = 0 then 0 else c i
  have hx : ∀ i, c i ≤ x i :=
    fun i ↦ if he : i = 0 then by simpa only [he,x,if_true] using hl
      else (if_neg he).symm.le
  ⟨x, if_pos rfl, if_neg hj.ne', fun i _ hi ↦
    have h1 := (g.edge_strict false v.length).monotone hi
    have hh := fixed_left_cell h hn g fit (h1.trans hu)
    let ⟨t, ht, hp, hq⟩ := hh.root
    have he : x (i+1) = c (i+1) := if_neg (Nat.succ_ne_zero _)
    ⟨he.trans_lt (hh.ordered.trans_le (hx i)), t,
      ⟨he.trans_lt ht.1, ht.2.trans_le (hx i)⟩, hp, hq⟩⟩

lemma fixed_right_span (h : Instance k v w) (hn : 3*k ≤ v.length)
    (g : Sector k θ) (fit : Fit v.length k Y) (hu : edgeY true k v.length θ J ≤ Y)
    (hd : J ≤ deg k v) :
    Span k v w (deg k v-J) (deg k v) (fixedCut true k v.length θ J)
      (fixedCut true k v.length θ 0) :=
  let c := fixedCut true k v.length θ
  ⟨fun i ↦ c (deg k v-i), by simp only [c, Nat.sub_sub_self hd], by simp only [c, Nat.sub_self],
    fun i hi hi' ↦
      have hj : deg k v-(i+1) < J := by omega
      have h1 := (g.edge_strict true v.length).monotone hj
      by simpa only [c, show deg k v-(i+1)+1 = deg k v-i by omega, Nat.sub_sub_self hi'.le]
        using fixed_right_cell h hn g fit (h1.trans hu) (hj.trans_le hd)⟩


/-- The fixed-layer theorem assuming only the central phase estimates and
    explicit numeric range tests. No endpoint approximation remains as input. -/
theorem signList_fixed {p : ℝ → ℝ} (h : Instance k v w) (hn : 3*k ≤ v.length)
    (g : Sector k θ) (fit : Fit v.length k Y) (hu : ∀ inv, edgeY inv k v.length θ J ≤ Y)
    (hj : 0 < J) (grid : PhaseGrid k v w J (deg k v-J)
      (fixedCut false k v.length θ J) (fixedCut true k v.length θ J) p) :
    SignList k v w :=
  have hh := grid.nonempty
  have hd : J ≤ deg k v := by omega
  have hl := fixed_left_span h hn g fit (hu false) hj
  have hr := fixed_right_span h hn g fit (hu true) hd
  have hz := Span.join (Nat.zero_le _) hh.le hl grid.span
  (Span.join (Nat.zero_le _) (Nat.sub_le _ _) hz hr).signList

end
end Prism

