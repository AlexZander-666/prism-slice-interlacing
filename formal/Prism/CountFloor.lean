import Prism.CountCeiling

open Finset

/-! Lower bounds by the zero/one choices in shifted coordinates. -/
namespace Prism

variable {e m n k d : ℕ} {v w c : List ℕ} {t : ℤ}

def Room (e m : ℕ) (c : List ℕ) := ∀ d ∈ c, e+1+e ≤ m*d

lemma box_pair (h : e+1+e ≤ m*d) :
    e ∈ box e m d ∧ e+1 ∈ box e m d :=
  ⟨mem_box.mpr ⟨le_rfl, by omega⟩, mem_box.mpr ⟨by omega, h⟩⟩

lemma ways_pair (h : e+1+e ≤ m*d) (c : List ℕ) (t : ℤ) :
    ways e m c (t-e) + ways e m c (t-↑(e+1:ℕ)) ≤ ways e m (d::c) t :=
  have hs : ({e,e+1} : Finset ℕ) ⊆ box e m d :=
    insert_subset (box_pair h).1 (singleton_subset_iff.mpr (box_pair h).2)
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ ↦ ways e m c (t-i))
    hs (fun _ _ _ ↦ Nat.zero_le _)
  by simpa only [ways_cons, sum_pair (Nat.ne_of_lt (Nat.lt_succ_self _))] using he


lemma ways_lower : ∀ (c : List ℕ), Room e m c → ∀ (T : ℕ) (t : ℤ),
    t - ↑(e*c.length : ℕ) = T → c.length.choose T ≤ ways e m c t
  | [], _, 0, t, ht => by
    have he : t = 0 := by simpa using ht
    simp [ways, fibre, he]
  | [], _, T+1, _, _ => by simp
  | d::c, h, T, t, ht =>
    have hb := h d List.mem_cons_self
    have hr : Room e m c := fun _ hh ↦ h _ (List.mem_cons_of_mem _ hh)
    have ht' : t-e-↑(e*c.length : ℕ) = T := by
      rw [List.length_cons, Nat.mul_succ, Nat.cast_add] at ht
      omega
    have h1 := ways_lower c hr T (t-e) ht'
    have h2 := ways_pair hb c t
    match T with
    | 0 => (show (d::c).length.choose 0 = c.length.choose 0 by simp).trans_le
        ((h1.trans (Nat.le_add_right _ _)).trans h2)
    | u+1 =>
      have h3 := ways_lower c hr u (t-↑(e+1:ℕ)) (by omega)
      by
        rw [List.length_cons, Nat.choose_succ_succ, Nat.add_comm]
        exact (Nat.add_le_add h1 h3).trans h2


lemma extra_lower (hd : 0 < d) (hm : e+1+e ≤ m) (c : List ℕ) (t : ℤ) :
    ways e m c (t-↑(e+1:ℕ)) ≤ extra e m d c t :=
  have hwide : e+1+e+1 ≤ m*(d+1) :=
    have h' : 1 ≤ m*d := Nat.mul_pos (by omega) hd
    by rw [Nat.mul_succ]; omega
  have hy := (box_pair (d := d+1) (e := e) (m := m) (by omega : e+1+e ≤ m*(d+1))).2
  have hh : min (e+1-e) (min (m-e) (m*(d+1)-e-(e+1))) = 1 := by omega
  have hu := single_le_sum
    (f := fun y ↦ min (y-e) (min (m-e) (m*(d+1)-e-y)) * ways e m c (t-y))
    (fun _ _ ↦ Nat.zero_le _) hy
  by simpa only [extra, hh, one_mul] using hu


lemma marked_lower (hd : 0 < d) (hm : e+1+e ≤ m)
    (hc : Room e m c) (hn : n = c.length+1) (T : ℕ) (ht : t-↑(e*n : ℕ) = T) :
    T * n.choose T ≤ n * extra e m d c t :=
  match T with
  | 0 => by simp
  | u+1 =>
    have ht' : t-↑(e+1:ℕ)-↑(e*c.length : ℕ) = u := by
      rw [hn, Nat.mul_succ, Nat.cast_add] at ht
      omega
    have h1 := (ways_lower c hc u _ ht').trans (extra_lower hd hm c t)
    have hr : (u+1)*n.choose (u+1) = n*c.length.choose u := by
      rw [hn, Nat.add_one_mul_choose_eq, Nat.mul_comm]
    hr.trans_le (Nat.mul_le_mul_left n h1)

lemma room_all (hm : e+1+e ≤ m) (hc : ∀ d ∈ c, 0 < d) : Room e m c :=
  fun _ hd ↦ hm.trans (Nat.le_mul_of_pos_right m (hc _ hd))

lemma total_zero (e m : ℕ) (c : List ℕ) (ht : t-↑(e*c.length : ℕ) = 0)
    (hc : ∀ d ∈ c, 2*e ≤ m*d) : 0 < ways e m c t :=
  have h : List.Forall₂ (fun y d ↦ e ≤ y ∧ y+e ≤ m*d) (List.replicate c.length e) c := by
    clear ht
    induction c with
    | nil => exact .nil
    | cons d c ih =>
      have hh := hc d List.mem_cons_self
      simp only [List.length_cons, List.replicate_succ, List.forall₂_cons]
      exact ⟨⟨le_rfl, by omega⟩, ih (fun _ hd ↦ hc _ (List.mem_cons_of_mem _ hd))⟩
  card_pos.mpr ⟨_, (mem_fibre _ _ _ _ _).mpr
    ⟨h, by simp [List.sum_replicate, Nat.mul_comm c.length, (sub_eq_zero.mp ht)]⟩⟩


lemma lower_zero_or_room (hc : ∀ d ∈ c, 0 < d) (hm : 2*e ≤ m) (T : ℕ)
    (hmore : 0 < T → e+1+e ≤ m) (ht : t-↑(e*c.length:ℕ) = T) :
    c.length.choose T ≤ ways e m c t :=
  if hz : T = 0 then
    have h1 := total_zero e m c (show t-↑(e*c.length:ℕ) = 0 by omega)
      (fun d hd ↦ hm.trans (Nat.le_mul_of_pos_right m (hc d hd)))
    by simpa only [hz, Nat.choose_zero_right] using (show 1 ≤ ways e m c t from h1)
  else ways_lower c (room_all (hmore (Nat.pos_of_ne_zero hz)) hc) T t ht

structure CoeffBounds (n T : ℕ) (A M : ℝ) : Prop where
  alo : n.choose T ≤ A
  ahi : A ≤ uncapped n T
  mlo : (T:ℝ) * n.choose T ≤ M
  mhi : M ≤ (T:ℝ) * uncapped n T

theorem bounded_fibre (h : Instance k v w) (he : e ≤ 1) (hm : 2*e ≤ m)
    (T : ℕ) (hmore : 0 < T → e+1+e ≤ m) (ht : t-↑(e*v.length:ℕ) = T) :
    CoeffBounds v.length T (ways e m v t)
      (v.length * ((ways e m w t:ℝ) - ↑(1-e:ℕ)*ways e m v t)) :=
  let ⟨d,c,hd,hv,hw⟩ := h.mark
  have hn : v.length = c.length+1 := hv.length_eq
  have hc : ∀ u ∈ c, 0 < u :=
    fun u hu ↦ h.positive u (hv.mem_iff.mpr (List.mem_cons_of_mem _ hu))
  have hid : (ways e m w t:ℝ) - ↑(1-e:ℕ)*ways e m v t = extra e m d c t := by
    rw [ways_perm e m hw, ways_perm e m hv, extra_id he hd, Nat.cast_add,
      Nat.cast_mul, add_sub_cancel_left]
  have h1 := lower_zero_or_room h.positive hm T hmore ht
  have h2 := ways_upper he (show 0 < v.length by omega) m T ht
  have h3 : T * v.length.choose T ≤ v.length * extra e m d c t :=
    if hz : T = 0 then by simp [hz]
    else
      have hf := hmore (Nat.pos_of_ne_zero hz)
      marked_lower hd hf (room_all hf hc) hn T ht
  have h4 := marked_upper he m d c hn T ht
  ⟨Nat.cast_le.mpr h1, h2, by rw [hid]; exact_mod_cast h3,
    by rw [hid]; exact_mod_cast h4⟩

end Prism

