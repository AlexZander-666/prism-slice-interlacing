import Prism.FixedValue

open Real Polynomial

/-! Transfer the residue signs to each actual marked split, including the
    extra factor at the reciprocal origin. -/
namespace Prism
noncomputable section

variable {k n j : ℕ} {v w : List ℕ} {inv : Bool} {θ y Y : ℝ}

lemma remove_scale {x c : ℝ} (hc : 0 < c) (h : 0 < (-1:ℝ)^j * (c*x)) :
    0 < (-1:ℝ)^j * x :=
  pos_of_mul_pos_right (by simpa only [mul_left_comm ((-1:ℝ)^j)] using h :
    0 < c*((-1:ℝ)^j * x)) hc.le

def edgeY (inv : Bool) (k n : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  phaseY θ (residue inv k n) j

lemma fixed_sample (h : Instance k v w) (hn : 3*k ≤ v.length)
    (g : Sector k θ) (fit : Fit v.length k Y) (hu : edgeY inv k v.length θ j ≤ Y) :
    0 < (-1:ℝ)^j * fixedEval inv k v.length v (edgeY inv k v.length θ j) :=
  have ht : 0 < edgeY inv k v.length θ j :=
    (by norm_num : (0:ℝ) < 1/8).trans_le (g.phaseY_bound _ _)
  let ⟨_,_,hC,_,hf⟩ := fixed_approx inv h hn fit ht hu
  remove_scale hC (section_actual_sample g (residue_lt inv h.level hn) hf)


lemma fixed_interior (h : Instance k v w) (hn : 3*k ≤ v.length) (g : Sector k θ)
    (fit : Fit v.length k Y) (hu : edgeY inv k v.length θ (j+1) ≤ Y)
    (hy : y ∈ Set.Ioo (edgeY inv k v.length θ j) (edgeY inv k v.length θ (j+1)))
    (hz : fixedEval inv k v.length v y = 0) :
    0 < (-1:ℝ)^(j+1) * fixedEval inv k v.length w y :=
  let r := residue inv k v.length
  have hlo := (g.phaseY_bound r j).trans hy.1.le
  have ht : 0 < y := (by norm_num : (0:ℝ) < 1/8).trans_le hlo
  have hs := g.phase_strict r
  have hl := (g.phaseY_band r j).1.trans_lt (hs hy.1)
  have hh := (hs hy.2).trans_eq (g.phaseY_exact (by omega))
  let ⟨C,D,_,hD,hf⟩ := fixed_approx inv h hn fit ht (hy.2.le.trans hu)
  have hh' := section_at_zero g (residue_lt inv h.level hn) hlo hl hh hf
    (mul_eq_zero_of_right C hz)
  have he := (Nat.cast_pos (α := ℝ)).mpr fit.length
  by
    simp only [hz, mul_zero, ite_self, sub_zero] at hh'
    exact remove_scale hD (remove_scale he hh')

lemma fixed_cont (inv : Bool) (k : ℕ) (hn : 0 < n) :
    ContinuousOn (fixedPoint inv k n) (Set.Ioi 0) :=
  have hp : ContinuousOn (fun x : ℝ ↦ -((x/n)^k)) (Set.Ioi 0) :=
    ((continuousOn_id.div_const (n:ℝ)).pow k).neg
  match inv with
  | false => hp
  | true => hp.inv₀ fun _ hx ↦
    neg_ne_zero.mpr (pow_pos (div_pos (show 0 < _ from hx) (Nat.cast_pos.mpr hn)) k).ne'

lemma eval_cont (inv : Bool) (k : ℕ) (hn : 0 < n) (c : List ℕ) :
    ContinuousOn (fixedEval inv k n c) (Set.Ioi 0) :=
  continuousOn_const.mul ((numerator k c).continuous.comp_continuousOn (fixed_cont inv k hn))


theorem fixed_witness (h : Instance k v w) (hn : 3*k ≤ v.length) (g : Sector k θ)
    (fit : Fit v.length k Y) (hu : edgeY inv k v.length θ (j+1) ≤ Y) :
    ∃ y ∈ Set.Ioo (edgeY inv k v.length θ j) (edgeY inv k v.length θ (j+1)),
      (numerator k v).eval (fixedPoint inv k v.length y) = 0 ∧
      0 < (-1:ℝ)^(j+1+edgeExponent inv k v.length w) *
        (numerator k w).eval (fixedPoint inv k v.length y) :=
  let a := edgeY inv k v.length θ j
  let b := edgeY inv k v.length θ (j+1)
  let f := fixedEval inv k v.length v
  have hab : a < b := g.phaseY_strict _ (Nat.lt_succ_self j)
  have ha : 0 < a :=
    (by norm_num : (0:ℝ) < 1/8).trans_le (g.phaseY_bound _ _)
  have h1 : 0 < (-1:ℝ)^(j+1) * f b := fixed_sample h hn g fit hu
  have h2 : (-1:ℝ)^(j+1) * f a < 0 := by
    simpa only [f, a, pow_succ, mul_neg_one, neg_mul, neg_lt_zero]
      using fixed_sample h hn g fit (inv := inv) (j := j) (hab.le.trans hu)
  have hc : ContinuousOn (fun t ↦ (-1:ℝ)^(j+1) * f t) (Set.Icc a b) :=
    continuousOn_const.mul ((eval_cont inv k fit.length v).mono
      (fun _ hy ↦ ha.trans_le hy.1))
  let ⟨y,hy,hz⟩ := intermediate_value_Ioo hab.le hc (Set.mem_Ioo.mpr ⟨h2,h1⟩)
  have hv : f y = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hp : (numerator k v).eval (fixedPoint inv k v.length y) = 0 :=
    (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by norm_num))
  have hq := fixed_interior h hn g fit hu hy hv
  ⟨y,hy,hp,by simpa only [fixedEval, pow_add, mul_assoc] using hq⟩

end
end Prism

