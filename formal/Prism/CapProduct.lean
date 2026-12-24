import Prism.TagCount
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def capProd (n T b : ℕ) : ℝ := ∏ i ∈ range (n-1), (1-(b:ℝ)/(T+↑(i+1:ℕ)))

def capQuot (n T b : ℕ) : ℝ := if b ≤ T then capProd n T b else 0

lemma uncapped_next (hn : 0 < n) (T : ℕ) :
    (uncapped (n+1) T:ℝ) = uncapped n T * (((T:ℝ)+n)/n) := by
  have hm : (n:ℝ)*uncapped (n+1) T = ((T:ℝ)+1)*uncapped n (T+1) := by
    exact_mod_cast marked_choose (T:=T) hn
  rw [← mul_div_assoc,eq_div_iff (Nat.cast_pos.mpr hn).ne']
  linarith only [hm,uncapped_step hn T]

lemma capProd_next (hn : 0 < n) (T b : ℕ) :
    capProd (n+1) T b = capProd n T b * (1-(b:ℝ)/(T+n:ℝ)) := by
  unfold capProd
  rw [Nat.add_sub_cancel]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hn]
  rw [prod_range_succ,Nat.sub_add_cancel hn]

lemma capProd_ratio (hn : 0 < n) (hb : b ≤ T) :
    (uncapped (n) (T-b) : ℝ) = uncapped n T * capProd n T b := by
  induction n,hn using Nat.le_induction with
  | base => simp [capProd,uncapped]
  | succ n hn ih =>
    rw [uncapped_next hn,uncapped_next hn,ih,capProd_next hn,Nat.cast_sub hb]
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    field_simp
    ring

lemma freeTag_eq (hn : 0 < n) (e m T s j : ℕ) :
    freeTag e m n T s j = (uncapped n T:ℂ)*↑(capQuot n T (capLoss e m s j)) := by
  rw [freeTag,capQuot]
  split
  next hb =>
    rw [←Nat.cast_sub hb,mixed_uncapped hn,capProd_ratio hn hb,Complex.ofReal_mul,
      Complex.ofReal_natCast]
  next hb =>
    rw [mixed_causal _ _ _ _ _ (by omega),Complex.ofReal_zero,mul_zero]

def normTag (e m n T s j : ℕ) : ℂ := capQuot n T (capLoss e m s j)

theorem norm_count (h : e ≤ 1) (he : 2*e ≤ m) (hc : ∀ d ∈ c, 0 < d)
    (hn : 0 < c.length) (T : ℕ) :
    (ways e m c ↑(T + e*c.length:ℕ) : ℂ) =
      uncapped c.length T * tags (normTag e m c.length T) c 0 0 := by
  rw [ways_tags h he hc,← tags_mul]
  exact tags_agree hc le_rfl fun a b _ _ ↦ freeTag_eq hn e m T a b


end
end Prism

