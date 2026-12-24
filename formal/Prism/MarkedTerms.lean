import Prism.PricePair
open Real Finset

/-! Keep the one parent mark and the two child marks separate from
    common nonempty subsets. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u p D B d : ℝ} {v w c a b : List ℕ}
variable {F G : ℕ → ℕ → ℂ} {z : ℂ}

def rowValue (k : ℕ) (c : List ℕ) (u : ℝ) :=
  (numerator k c).eval (-(u^k)) / (1 - (-(u^k)))^c.length

def pairedValue (k : ℕ) (v w : List ℕ) (u : ℝ) :=
  rowValue k w u - (pole u (π/k)).re * rowValue k v u

def massFactor (k n : ℕ) (u : ℝ) := (1+penalty k n u)^n

def pairCost (k n : ℕ) (u : ℝ) :=
  2*k*(massFactor k n u-1) + 3*k*discount k n u*massFactor k n u

lemma row_perm (h : v.Perm w) (k : ℕ) (u : ℝ) : rowValue k v u = rowValue k w u :=
  have hh : closedSeq k v = closedSeq k w :=
    funext fun t ↦ by simp only [closedSeq, count_perm h]
  by rw [rowValue,rowValue,numerator,numerator,hh,h.length_eq]

lemma row_trace (hk : 3 ≤ k) (hn : 2*k ≤ v.length) (hv : ∀ d ∈ v, 0 < d)
    (hu : 0 < u) :
    (rowValue k v u : ℂ) = labels (traceRow k v.length u) v k 0 :=
  negative_filter (pow_pos hu k) (by omega : 0 < k) (by omega) hv

lemma row_error (hk : 3 ≤ k) (hn : 2*k ≤ v.length) (hv : ∀ d ∈ v, 0 < d)
    (hu : 0 < u) :
    ‖(rowValue k v u : ℂ) - traceRow k v.length u k 0‖ ≤
      (massFactor k v.length u-1)*‖pole u (π/k)‖^v.length := by
  rw [row_trace hk hn hv hu]
  exact (traceRow_bound hu hk hn).rest (by omega) _ hv

lemma extra_pair (hk : 0 < k) (hf : LabelBound k p D F)
    (hg : LabelBound k p (D*B) G) (hz : ‖z‖ ≤ B)
    (ha : a.length = 1) (hb : b.length = 2)
    (hv : ∀ d ∈ a++c, 0 < d) (hw : ∀ d ∈ b++c, 0 < d) (hn : c.length+1 ≤ n) :
    ‖(labels G (b++c) k 0 - z*labels F (a++c) k 0) -
      (labels G c k 0 - z*labels F c k 0)‖ ≤ 3*p*(D*B)*(1+p)^n :=
  have h1 := hf.head hk a hv (by rw [List.length_append,ha]; omega : (a++c).length ≤ n+1)
  have h2 := hg.head hk b hw (by rw [List.length_append,hb]; omega : (b++c).length ≤ n+1)
  have h3 := mul_le_mul hz h1 (norm_nonneg _) ((norm_nonneg _).trans hz)
  by
    rw [ha, Nat.cast_one, ← norm_mul] at h3
    rw [hb, Nat.cast_ofNat] at h2
    rw [sub_sub_sub_comm,← mul_sub]
    exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))


lemma Instance.peel (h : Instance k v w) (hk : 3 ≤ k) (hn : 2*k ≤ v.length)
    (hu : 0 < u) :
    ∃ c : List ℕ, c.length+1 = v.length ∧ (∀ d ∈ c, 0 < d) ∧
    ‖(pairedValue k v w u:ℂ) - labels (traceDiff k v.length u) c k 0‖ ≤
      3*penalty k v.length u * (‖pole u (π/k)‖^v.length*‖pole u (π/k)‖) *
        massFactor k v.length u :=
  let ⟨d,c,_,hv,hw⟩ := h.mark
  have hv' := fun i (hi : i ∈ (d+1)::c) ↦ h.positive i (hv.mem_iff.mpr hi)
  have hw' := fun i (hi : i ∈ 1::d::c) ↦ h.child_positive i (hw.mem_iff.mpr hi)
  have hl : c.length+1 = v.length := hv.length_eq.symm
  have hf := traceRow_bound hu hk hn
  have hg := traceNext_bound hu hk hn
  have hz : ‖((pole u (π/k)).re : ℂ)‖ ≤ ‖pole u (π/k)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have ha := row_trace hk (by rw [← hv.length_eq]; exact hn) hv' hu
  have hb := row_trace hk (by rw [← hw.length_eq,h.length]; omega) hw' hu
  ⟨c, hl, fun i hi ↦ hv' i (List.mem_cons_of_mem _ hi), by
    rw [pow_succ] at hg
    rw [← hv.length_eq] at ha
    rw [← hw.length_eq,h.length] at hb
    rw [pairedValue,row_perm hv,row_perm hw,Complex.ofReal_sub,Complex.ofReal_mul,ha,hb]
    unfold traceDiff
    rw [labels_difference]
    exact extra_pair (by omega) hf hg hz (a:=[d+1]) (b:=[1,d]) rfl rfl hv' hw' hl.le⟩

theorem pair_error (h : Instance k v w) (hk : 3 ≤ k) (hn : 2*k ≤ v.length)
    (hu : 0 < u) :
    ‖(pairedValue k v w u:ℂ) - traceDiff k v.length u k 0‖ ≤
      pairCost k v.length u * (pole u (π/k)).im * ‖pole u (π/k)‖^v.length :=
  let ⟨c,hl,hc,he⟩ := h.peel hk hn hu
  have g := sector_level h.level
  have ht := traceDiff_bound hu hk hn
  have hr := ht.rest (by omega) c hc
  have hp := penalty_pos hu k v.length
  have hh : (1+penalty k v.length u)^c.length ≤ massFactor k v.length u :=
    pow_le_pow_right₀ (le_add_of_nonneg_right hp.le) (by omega)
  have hs := hr.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hh 1) ht.scale)
  have hj := mul_le_mul_of_nonneg_right (g.touched hu v.length)
    (show 0 ≤ ‖pole u (π/k)‖^v.length * massFactor k v.length u by
      unfold massFactor; positivity)
  have hx := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hs)
  by unfold pairCost; linarith only [hx,hj]

end
end Prism
