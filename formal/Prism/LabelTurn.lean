import Prism.Signed
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section

variable {E : Type*} [AddCommMonoid E] {z : E} {v w : List ℕ} {c : ℕ}
variable (f : E → ℂ) (a : ℕ → E)

lemma list_map_difference {A M : Type*} [AddCommGroup M] (l : List A) (g h : A → M) :
    (l.map (fun i ↦ g i - h i)).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; abel

lemma turn_zed (v : List ℕ) (z : E) :
    turn (zed f a v z) =
      -(v.map fun c : ℕ ↦ (c:ℂ⟦X⟧)*X^c*zed f a (v.erase c) (z+a c)).sum := by
  induction v generalizing z with
  | nil => simp [zed,turn]
  | cons d v ih =>
    rw [zed,turn_sub,turn_mul,turn_Xpow,ih,ih,List.map_cons,List.sum_cons,List.erase_cons_head]
    have h :
        (v.map fun c : ℕ ↦ (c:ℂ⟦X⟧)*X^c*zed f a ((d::v).erase c) (z+a c)).sum =
        (v.map fun c : ℕ ↦ (c:ℂ⟦X⟧)*X^c*zed f a (v.erase c) (z+a c)).sum -
        X^d * (v.map fun c : ℕ ↦ (c:ℂ⟦X⟧)*X^c*zed f a (v.erase c) (z+a d+a c)).sum := by
      rw [←List.sum_map_mul_left, ←list_map_difference]
      congr 1
      apply List.map_congr_left
      intro c hc
      rw [zed_tail f a hc,add_right_comm z (a c) (a d)]
      ring
    rw [h]
    ring

def pick (v : List ℕ) (z : E) (c : ℕ) :=
  zed f a (v.erase c) (z+a c) * (zed f a v z)⁻¹

lemma spin_zed (v : List ℕ) (z : E) :
    spin (zed f a v z) =
      -(v.map fun c : ℕ ↦ (c:ℂ⟦X⟧)*X^c*pick f a v z c).sum := by
  rw [spin,turn_zed,neg_mul,←List.sum_map_mul_right]
  simp only [mul_assoc,pick]

lemma pick_eq (hv : ∀ d ∈ v, 0 < d) (hc : c ∈ v) (z : E) :
    let Q := zed f a (v.erase c) (z+a c) * (zed f a (v.erase c) z)⁻¹
    pick f a v z c = Q + X^c * (Q * pick f a v z c) := by
  have ht : ∀ d ∈ v.erase c, 0 < d := fun d hd ↦ hv d (List.mem_of_mem_erase hd : d ∈ v)
  have e : zed f a (v.erase c) z = zed f a v z + X^c * zed f a (v.erase c) (z+a c) :=
    (sub_eq_iff_eq_add.mp (zed_erase f a hc z).symm)
  have hu := PowerSeries.mul_inv_cancel _ (zed_unit f a ht z)
  have hw := PowerSeries.mul_inv_cancel _ (zed_unit f a hv z)
  dsimp only [pick]
  linear_combination (zed f a (v.erase c) (z+a c) * (zed f a v z)⁻¹ *
    (zed f a (v.erase c) z)⁻¹) * e -
    (zed f a (v.erase c) (z+a c) * (zed f a v z)⁻¹) * hu +
    (zed f a (v.erase c) (z+a c) * (zed f a (v.erase c) z)⁻¹) * hw

end
end Prism

