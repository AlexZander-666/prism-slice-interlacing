import Prism.RadialBase
open Real

/-! Algebraic bound (R1) for all unmarked and marked shifts with k ≥ 3. -/
namespace Prism
noncomputable section

variable {k l : ℕ} {v w θ β h δ : ℝ}

lemma radial_flat (hv : 0 < v) (h1 : v ≤ 1) (hc : 1/2 ≤ cos θ)
    (hd : 0 ≤ δ) (ha : v*δ/100 ≤ distSq w β - distSq v θ) :
    (1+v*δ/100) * distSq v θ ≤ distSq w β := by
  linarith only [ha,mul_le_mul_of_nonneg_left (dist_le_one hv h1 hc)
    (show 0 ≤ v*δ by positivity)]

lemma radial_far (hv : 0 < v) (h1 : v ≤ 1) (hw : 0 < w) (hle : w ≤ v)
    (hθ : 0 < θ) (hh : θ ≤ π/4) (hβ : β ≤ π/2) (hb : θ < β)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hs : v*δ*(1-v) ≤ v-w)
    (ha : v ≤ 2/3 ∨ w ≤ 3*v/8) :
    (1+v*δ/100)*distSq v θ ≤ distSq w β :=
  have hc := cos_quarter hθ.le hh
  have he := cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith only [pi_pos,hβ] : β ≤ π) hb.le
  have ht := mul_le_mul_of_nonneg_left he hw.le
  have hl : v*δ/100 ≤ (v-w)*(2*cos θ-v-w) :=
    ha.elim
      (fun hx ↦
        have h2 : v*δ/3 ≤ v-w := by
          linarith only [hs,mul_le_mul_of_nonneg_left hx (mul_nonneg hv.le hd)]
        have h3 : 1/15 ≤ 2*cos θ-v-w := by linarith only [hx,hle,hc]
        by linarith only [mul_le_mul h2 h3 (by norm_num) (sub_nonneg.mpr hle),
          mul_nonneg hv.le hd])
      (fun hx ↦
        have h2 : 5*v/8 ≤ v-w := by linarith only [hx]
        have h3 : 1/40 ≤ 2*cos θ-v-w := by linarith only [hx,h1,hc]
        by linarith only [mul_le_mul h2 h3 (by norm_num) (sub_nonneg.mpr hle),
          mul_le_mul_of_nonneg_left hd' hv.le,hv])
  radial_flat hv h1 (by linarith only [hc]) hd (by unfold distSq; linarith only [hl,ht])

lemma radial_near (hv : 0 < v) (h1 : v ≤ 1) (hw : 1/4 ≤ w) (hle : w ≤ v)
    (hθ : 0 < θ) (hh : θ ≤ π/4) (hβ : β ≤ π/2) (hb : θ < β)
    (hd : 0 ≤ δ) (hd' : δ ≤ h) (he : β = (1+h)*θ)
    (hs : v*δ*(1-v) ≤ v-w) (ht : v-w ≤ h/3) :
    (1+v*δ/100)*distSq v θ ≤ distSq w β :=
  have hp := hd.trans hd'
  have hgap : 25/36 * h * θ^2 ≤ cos θ-cos β :=
    by rw [mul_assoc, ← show θ*(β-θ) = h*θ^2 by rw [he]; ring, ← mul_assoc]; exact cos_gap hθ hh hβ hb
  have ha := mul_le_mul hw hgap (by positivity) (by linarith only [hw])
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=θ))
    (sub_nonneg.mpr hle)
  have hl := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h1)
  have hu := mul_le_mul_of_nonneg_right ht (sq_nonneg θ)
  have hn := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1-w by linarith only [h1,hle])
  have hx := mul_le_mul_of_nonneg_right
    (show v*δ ≤ h by linarith only [mul_le_mul_of_nonneg_right h1 hd,hd']) (sq_nonneg θ)
  have hz := mul_le_mul_of_nonneg_left (dist_upper hv h1 θ) (mul_nonneg hv.le hd)
  by
    unfold distSq at hz ⊢
    linarith only [ha,hc,hl,hu,hn,hx,hz,mul_nonneg hp (sq_nonneg θ),
      mul_nonneg (mul_nonneg hv.le hd) (sq_nonneg (1-v))]


lemma loss_mem (hl : 0 < l) (hk : l ≤ k) : 0 ≤ loss k l ∧ loss k l ≤ 1 :=
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (hl.trans_le hk)
  ⟨sub_nonneg.mpr ((div_le_one hp).mpr (Nat.cast_le.mpr hk)), sub_le_self _ (by positivity)⟩

lemma loss_eq (hl : 0 < l) (hk : l ≤ k) :
    (1+((k:ℝ)/l-1)) * loss k l = (k:ℝ)/l-1 :=
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (hl.trans_le hk)
  by unfold loss; field_simp; ring

lemma smaller_le (hl : 0 < l) (hk : l ≤ k) (hv : 0 < v) (h1 : v ≤ 1) :
    smaller k l v ≤ v := by
  rw [smaller_rpow hv]
  exact Real.rpow_le_self_of_le_one hv.le h1
    ((one_le_div (Nat.cast_pos.mpr hl)).mpr (Nat.cast_le.mpr hk))

lemma radial_large (hk : 4 ≤ k) (hl : 2 ≤ l) (hb : l < k)
    (hv : 0 < v) (h1 : v ≤ 1) :
    (1+v*loss k l/100)*distSq v (π/k) ≤ distSq (smaller k l v) (π/l) :=
  let h := (k:ℝ)/l-1
  have hp : 0 < l := by omega
  have hx : 0 < (l:ℝ) := Nat.cast_pos.mpr hp
  have hy : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : 0 < π/k := by positivity
  have hh : π/k ≤ π/4 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hk)
  have hβ : π/l ≤ π/2 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hl)
  have ha : π/k < π/l := div_lt_div_of_pos_left pi_pos hx (Nat.cast_lt.mpr hb)
  have hpos : 0 ≤ h := sub_nonneg.mpr ((one_le_div hx).mpr (Nat.cast_le.mpr hb.le))
  have he : π/l = (1+h)*(π/k) := by unfold h; field_simp; ring
  have hr : smaller k l v = v^(1+h) := by
    rw [smaller_rpow hv, show 1+h=(k:ℝ)/l by unfold h; ring]
  have hz := loss_eq hp hb.le
  have ⟨hw,hle,hs,ht⟩ := radial_shift hv h1 hpos hz hr
  have ⟨hd,hd'⟩ := loss_mem hp hb.le
  if ht' : v ≤ 2/3 ∨ smaller k l v ≤ 3*v/8 then
    radial_far hv h1 hw hle hθ hh hβ ha hd hd' hs ht'
  else
    have hu := not_or.mp ht'
    have h2 := lt_of_not_ge hu.1
    have h3 := lt_of_not_ge hu.2
    radial_near hv h1 (by linarith only [h2,h3]) hle hθ hh hβ ha hd
      (by change (1+h)*loss k l=h at hz; linarith only [hz, mul_nonneg hpos hd])
      he hs (by linarith only [ht, mul_le_mul_of_nonneg_left h2.le hpos])


lemma radial_last (hk : 4 ≤ k) (hv : 0 < v) (h1 : v ≤ 1) :
    (1+v*loss k 1/100)*distSq v (π/k) ≤ distSq (smaller k 1 v) (π/(1:ℕ)) :=
  have hh : π/k ≤ π/4 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hk)
  have hc := cos_quarter (by positivity) hh
  have hw : 0 < smaller k 1 v := Real.rpow_pos_of_pos (pow_pos hv _) _
  have hd := loss_mem Nat.one_pos (show 1 ≤ k by omega)
  radial_flat hv h1 (by linarith only [hc]) hd.1 (by
    rw [Nat.cast_one, div_one,distSq,cos_pi,distSq]
    linarith only [mul_le_mul_of_nonneg_left hd.2 hv.le, mul_le_mul_of_nonneg_left hc hv.le,
      mul_le_mul_of_nonneg_left h1 hv.le, sq_nonneg (smaller k 1 v), hw,hv])

lemma radial_three (hl : 0 < l) (hk : l < 3) (hv : 0 < v) (h1 : v ≤ 1) :
    (1+v*loss 3 l/100)*distSq v (π/(3:ℕ)) ≤ distSq (smaller 3 l v) (π/l) :=
  have hd := loss_mem hl hk.le
  have hc : cos (π / (3:ℕ)) = 1/2 := by norm_num [Real.cos_pi_div_three]
  have hh : 1+v^3 ≤ distSq (smaller 3 l v) (π/l) := by
    have he : smaller 3 l v ^ l = v^3 := Real.rpow_inv_natCast_pow (pow_pos hv 3).le hl.ne'
    unfold distSq
    interval_cases l
    · rw [pow_one] at he
      rw [Nat.cast_one,div_one,cos_pi,he]
      linarith only [sq_nonneg (v^3),pow_pos hv 3]
    · rw [Nat.cast_ofNat,cos_pi_div_two,he]
      ring_nf
      exact le_rfl
  radial_flat hv h1 hc.ge hd.1 (by
    unfold distSq at hh ⊢
    rw [hc]
    linarith only [hh, mul_le_mul_of_nonneg_left hd.2 hv.le,hv, mul_nonneg hv.le (sq_nonneg (v-1/2))])

theorem radial_sq (hk : 3 ≤ k) (hl : 0 < l) (hb : l < k)
    (hv : 0 < v) (h1 : v ≤ 1) :
    (1+v*loss k l/100)*distSq v (π/k) ≤ distSq (smaller k l v) (π/l) :=
  if h : k=3 then by subst k; exact radial_three hl hb hv h1
  else if h' : l=1 then by subst l; exact radial_last (by omega) hv h1
  else radial_large (by omega) (by omega) hb hv h1

end
end Prism
