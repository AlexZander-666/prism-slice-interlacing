import Prism.FromEnds

open Polynomial Real

/-! A central segment from F1 or B1 and the seam
    estimates B6. Amplitudes and the multiple subtracted may vary with t. -/
namespace Prism

variable {v w : List ℕ} {k l h j : ℕ} {a b x y t : ℝ} {p : ℝ → ℝ}

def Coupling (k : ℕ) (v w : List ℕ) (t p : ℝ) : Prop :=
  ∃ A B M : ℝ, 0 < B ∧ 0 < M ∧
    |((numerator k v).eval t / (1-t)^v.length) / M - cos p| < 4/5 ∧
    |((numerator k w).eval t / (1-t)^(v.length+1) -
      A * ((numerator k v).eval t / (1-t)^v.length)) / (B*M) + sin p| < 1/4

structure PhaseGrid (k : ℕ) (v w : List ℕ) (l h : ℕ) (a b : ℝ) (p : ℝ → ℝ) : Prop where
  nonempty : l < h
  ordered : b < a
  negative : a < 0
  cont : ContinuousOn p (Set.Icc b a)
  anti : AntitoneOn p (Set.Icc b a)
  first : |p a - l * π| ≤ 1/2
  last : |p b - h * π| ≤ 1/2
  bound : ∀ t ∈ Set.Icc b a, Coupling k v w t (p t)

lemma grid_order (hlh : l < h) (hx : |x-l*π| ≤ 1/2) (hy : |y-h*π| ≤ 1/2) :
    x < y :=
  have he : (l : ℝ) + 1 ≤ h := by exact_mod_cast hlh
  have hh := mul_le_mul_of_nonneg_right he pi_pos.le
  by linarith only [hh, (abs_le.mp hx).2, (abs_le.mp hy).1, two_le_pi]

lemma PhaseGrid.internal (g : PhaseGrid k v w l h a b p) (hl : l < j) (hh : j < h) :
    ∃ t ∈ Set.Icc b a, p t = j*π :=
  have hz : |j*π - j*π| ≤ 1/2 := by rw [sub_self, abs_zero]; norm_num
  intermediate_value_Icc' g.ordered.le g.cont
    (Set.mem_Icc.mpr ⟨(grid_order hl g.first hz).le, (grid_order hh hz g.last).le⟩)


lemma PhaseGrid.grid (g : PhaseGrid k v w l h a b p) :
    ∃ c : ℕ → ℝ, c l = a ∧ c h = b ∧
      ∀ i, l ≤ i → i ≤ h → c i ∈ Set.Icc b a ∧ |p (c i) - i*π| ≤ 1/2 :=
  let c := fun i ↦ if q : l < i ∧ i < h then (g.internal q.1 q.2).choose else
    if i = l then a else b
  have hc : c l = a := by simp only [c, lt_self_iff_false, false_and, ↓reduceDIte, if_true]
  have hd : c h = b := by simp only [c, lt_self_iff_false, and_false, ↓reduceDIte, if_neg g.nonempty.ne']
  have hn : ∀ i, l < i → i < h → c i ∈ Set.Icc b a ∧ p (c i) = i*π :=
    fun i hi hj ↦ by simpa only [c, dif_pos (And.intro hi hj)] using (g.internal hi hj).choose_spec
  ⟨c, hc, hd, fun i hi hj ↦
    if hi' : i = l then by
      simpa only [hi', hc] using And.intro (Set.right_mem_Icc.mpr g.ordered.le) g.first
    else if hj' : i = h then by
      simpa only [hj', hd] using And.intro (Set.left_mem_Icc.mpr g.ordered.le) g.last
    else
      have ht := hn i (lt_of_le_of_ne hi (Ne.symm hi')) (lt_of_le_of_ne hj hj')
      ⟨ht.1, by rw [ht.2, sub_self, abs_zero]; norm_num⟩⟩


lemma PhaseGrid.sample (g : PhaseGrid k v w l h a b p)
    (ht : t ∈ Set.Icc b a) (he : |p t - j * π| ≤ 1/2) :
    0 < (-1 : ℝ)^j * (numerator k v).eval t :=
  let ⟨_, _, _, _, hM, hc, _⟩ := g.bound t ht
  phase_sample v.length j (ht.2.trans_lt g.negative) he hM hc

lemma PhaseGrid.cell (g : PhaseGrid k v w l h a b p)
    (hx : x ∈ Set.Icc b a ∧ |p x - j * π| ≤ 1/2)
    (hy : y ∈ Set.Icc b a ∧ |p y - (↑(j+1 : ℕ) : ℝ) * π| ≤ 1/2) :
    Cell k v w j x y :=
  have hxy : y < x := lt_of_not_ge fun h' ↦
    (grid_order (Nat.lt_succ_self _) hx.2 hy.2).not_ge (g.anti hx.1 hy.1 h')
  cell_of_signs hxy (g.sample hx.1 hx.2) (g.sample hy.1 hy.2) fun t ht hz ↦
    have ht' : t ∈ Set.Icc b a := ⟨hy.1.1.trans ht.1.le, ht.2.le.trans hx.1.2⟩
    have hl : j*π - 1/2 ≤ p t :=
      le_trans (by linarith only [(abs_le.mp hx.2).1]) (g.anti ht' hx.1 ht.2.le)
    have hu : p t ≤ (↑(j+1 : ℕ) : ℝ)*π + 1/2 :=
      le_trans (g.anti hy.1 ht' ht.1.le) (by linarith only [(abs_le.mp hy.2).2])
    let ⟨_, _, _, hB, hM, hc, hs⟩ := g.bound t ht'
    phase_gap (ht'.2.trans_lt g.negative) hl hu hB hM hc hs hz

theorem PhaseGrid.span (g : PhaseGrid k v w l h a b p) : Span k v w l h a b :=
  let ⟨c, hc, hd, he⟩ := g.grid
  ⟨c, hc, hd, fun i hi hj ↦ g.cell (he i hi hj.le) (he (i+1) (by omega) hj)⟩


/-- The large-layer assembly. Each endpoint can have a different length, a
    different tilt and a different family of radii. -/
theorem signList_of_three {L R : ℕ} {r s T U : ℕ → ℝ}
    (hv : Instance k v w) (hn : 2*k ≤ v.length)
    (el : EdgeData false k v w L r T) (er : EdgeData true k v w R s U) (hr : 0 < R)
    (g : PhaseGrid k v w L (deg k v-R) (-r L) (-s R)⁻¹ p) : SignList k v w :=
  have hh := g.nonempty
  have hd : R ≤ deg k v := by omega
  have hx := el.left_span hv hn
  let ⟨_, hy⟩ := er.right_span hv hn hd hr
  have hz := Span.join (Nat.zero_le _) hh.le hx g.span
  (Span.join (Nat.zero_le _) (Nat.sub_le _ _) hz hy).signList

/-- Edge hypotheses up to a specified seam value, with the other radii eliminated. -/
def EdgeTest (inv : Bool) (k : ℕ) (v w : List ℕ) (J : ℕ) (s : ℝ) : Prop :=
  let A := edgeCount inv k v.length v
  0 < s ∧ s < 1 ∧ Steps A (J+1) ∧
    |log s + (slope A J + slope A (J+1))/2| ≤ 1/4 ∧
    ∃ T, TiltedRatio (ratio inv k v w) T (J+1) ((v.length : ℝ)/k)

lemma EdgeTest.realize {inv : Bool} {J : ℕ}
    (e : EdgeTest inv k v w J a) :
    ∃ r T, EdgeData inv k v w (J+1) r T ∧ r (J+1) = a :=
  let ⟨hs, h1, st, hc, T, ht⟩ := e
  let ⟨r, hr, he⟩ := radii_of_seam st hs h1 hc
  ⟨r, T, ⟨hr, ht⟩, he⟩

theorem signList_at_seams {L R : ℕ} (hv : Instance k v w) (hn : 2*k ≤ v.length)
    (el : EdgeTest false k v w L a) (er : EdgeTest true k v w R b)
    (g : PhaseGrid k v w (L+1) (deg k v-(R+1)) (-a) (-b)⁻¹ p) : SignList k v w :=
  let ⟨_, _, hl, he⟩ := el.realize
  let ⟨_, _, hr, hf⟩ := er.realize
  signList_of_three hv hn hl hr (Nat.succ_pos _) (p := p) (by rw [he, hf]; exact g)

end Prism

