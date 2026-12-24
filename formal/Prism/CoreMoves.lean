import Prism.CoreReal
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}


def transfer (k : ℕ) (v : List ℕ) (a b : ℂ) := coreAmp k v b / coreAmp k v a

lemma BulkFrame.transfer_eq (g : BulkFrame x k v.length) (h : Instance k v l)
    (ha : ‖a‖ ≤ 1/2000) (hb : ‖b‖ ≤ 1/2000) :
    transfer k v a b = Complex.exp (coreL k v b - coreL k v a) := by
  rw [transfer,Complex.exp_sub,(g.amps h (ha.trans (by norm_num))).1,
    (g.amps h (hb.trans (by norm_num))).1]

lemma BulkFrame.ratio_le (g : BulkFrame x k v.length) (h : Instance k v l)
    (ha : ‖a‖ ≤ 1/2000) :
    1/2 ≤ ‖coreAmp k l a / coreAmp k v a‖ := by
  have ht := (g.amps h (ha.trans (by norm_num))).2.2
  unfold coreV at ht
  have he := norm_sub_norm_le (1:ℂ) (coreAmp k l a/coreAmp k v a)
  rw [norm_one,norm_sub_rev] at he
  have hh := g.scale.huge.light (by linarith only [g.scale.huge.hi] : 1000*1 ≤ x)
    (by decide : 0 < 250)
  linarith only [ht,he,hh]

lemma BulkFrame.transport (g : BulkFrame x k v.length) (h : Instance k v l)
    (ha : ‖a‖ ≤ 1/2000) (hb : ‖b‖ ≤ 1/2000) :
    RelErr (transfer k l a b) (transfer k v a b) (2*(1/x^200)*‖b-a‖) := by
  refine ⟨?_,?_⟩
  · rw [g.transfer_eq h ha hb]
    exact Complex.exp_ne_zero _
  · have hd := g.ratio_le h ha
    have hh : coreAmp k l a / coreAmp k v a ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hd)
    have ht := (g.variation h ha hb).2
    rw [coreV,coreV,sub_sub_sub_cancel_right] at ht
    rw [transfer,transfer,div_div_div_comm,div_sub_one hh,norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hh)]
    have hp := g.scale.huge.pos
    linarith only [ht,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1/x^200*‖b-a‖)]

def allowance (r : ℝ) := exp (r/10^6)

structure Transport (k : ℕ) (r : ℝ) (P Q : ℂ) : Prop where
  level : 1 ≤ r
  bound : ‖P‖ ≤ allowance r
  main : r = 1 → ‖P-1‖ ≤ 1/10000
  relative : RelErr Q P (r/(10^5*k:ℝ))

lemma BulkFrame.prices (g : BulkFrame x k v.length) (h : Instance k v l)
    (ha : ‖a‖ ≤ 1/2000) (hb : ‖b‖ ≤ 1/2000)
    (hr : 1 ≤ r) (hd : ‖b-a‖ ≤ 4*r/k) :
    Transport k r (transfer k v a b) (transfer k l a b) := by
  have hk := g.scale.pos
  have hx := g.scale.huge
  have hp := hx.pos
  have hr0 := zero_lt_one.trans_le hr
  have hh := (g.variation h ha hb).1.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have he : ‖coreL k v b-coreL k v a‖ ≤ r/10^6 :=
    hh.trans (by field_simp;linarith only [hx.hi,hx.higher (by decide : 0 < 200)])
  refine ⟨hr,?_,?_,(g.transport h ha hb).mono ?_⟩
  · rw [g.transfer_eq h ha hb, Complex.norm_exp,allowance]
    exact exp_le_exp.mpr ((Complex.re_le_norm _).trans he)
  · intro hr1
    rw [hr1] at he
    rw [g.transfer_eq h ha hb]
    exact (Complex.norm_exp_sub_one_le (he.trans (by norm_num))).trans (by linarith only [he])
  · apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*(1/x^200))).trans
    field_simp
    linarith only [hx.hi,hx.higher (by decide : 0 < 200)]


end
end Prism

