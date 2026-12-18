import TicketEstimate
import TrimCount
import WindowCharge
import LateWindows

open Filter Real Finset
open scoped Classical
noncomputable section
namespace Irregular

def trimmedTicket (q : Resets) (O : Set ℕ) (F V : ℕ → ℝ) (m : ℕ) (u : Eligible q) :=
  ∃ (L : Finset ℕ) (v : ℕ → ℕ) (t : ℕ),
    L ⊆ longBlocks q u.val.2 ∧
    (∀ k ∈ L, v k ∈ (blockWindow q k).times ∧
      keepSegment O m (q.s k) (lastDate q k) (v k)) ∧
    t ∈ eligibleTimes q u.val ∧
    slab V t + (∑ k ∈ L, max (slab V (v k) - q.g (lastDate q k+1)) 0) + resetBuffer q u <
    trimmed O F m (q.s u.val.2) (2^u.val.1) t +
      ∑ k ∈ L, trimmed O F m (q.s k) (lastDate q k) (v k)

/-- Finite transfer for one selected test. The final slab is charged
    even if there are too few remaining observations in that segment. -/
theorem ticket_of_selection (q : Resets) (O : Set ℕ) (F S V : ℕ → ℝ) (m : ℕ)
    {D C : ℝ} (hd : 0 ≤ D) (hc : 0 ≤ C) (hV : ∀ t, V t ≤ S t+D)
    (h : ∀ s b t : ℕ, 0 < s → s ≤ t → t ≤ 2*b → (s < q.s m → t ≤ q.s m) →
      F t-F (s-1) ≤ trimmed O F (q.s m) s b t + C*(b:ℝ)^(3/10:ℝ))
    (u : Eligible q)
    (hu : (C+D)*((2:ℝ)^u.val.1)^(3/10:ℝ) +
      (∑ k ∈ longBlocks q u.val.2, (C+D)*(lastDate q k:ℝ)^(3/10:ℝ)) ≤ resetBuffer q u)
    (hs : Selected (exactCalendar q u).test
      (cumulativeTrace (exactCalendar q u) F S) (2*resetBuffer q u)) :
    trimmedTicket q O F V (q.s m) u := by
  obtain ⟨L,v,t,hL,hv,ht,hpos⟩ := hs
  let p := fun k => keepSegment O (q.s m) (q.s k) (lastDate q k) (v k)
  let R := fun k => trimmed O F (q.s m) (q.s k) (lastDate q k) (v k)
  let e := fun k => C*(lastDate q k:ℝ)^(3/10:ℝ)
  refine ⟨L.filter p,v,t,(filter_subset _ _).trans hL,?_,ht,?_⟩
  · exact fun k hk => ⟨hv k (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  let T : ℕ := 2^u.val.1
  let Z := cumulativeTrace (exactCalendar q u) F S
  have hdel (k a : ℕ) (ha : a ≤ lastDate q k) (hk : q.s k < q.s m) : a ≤ q.s m :=
    ha.trans (block_order q (q.mono.lt_iff_lt.mp hk)).le
  have hcst (b : ℕ) (hb : 0 < b) :
      C*(b:ℝ)^(3/10:ℝ)+D ≤ (C+D)*(b:ℝ)^(3/10:ℝ) := by
    rw [add_mul]
    exact add_le_add_right (le_mul_of_one_le_right hd
      (Real.one_le_rpow (by exact_mod_cast hb) (by norm_num))) _
  refine ticket_charge (exactCalendar q u).test Z L v t p R V e _
    (C*(T:ℝ)^(3/10:ℝ)) (resetBuffer q u) hd hV hpos ?_ ?_ ?_ ?_
  · intro k hk
    have hh := mem_Icc.mp (hv k hk)
    exact h (q.s k) _ _ (block_bounds q k).1 hh.1 (by omega) (hdel k _ hh.2)
  · intro k hk hp
    unfold R trimmed
    rw [ite_eq_right hp]
  · obtain ⟨hm,_,ht',_⟩ := mem_filter.mp (show t ∈ eligibleTimes q u.val from ht)
    have hh := mem_Icc.mp hm
    rw [pow_succ,mul_comm] at ht'
    exact h _ T t (block_bounds q _).1 hh.1 ht'.le (hdel _ t hh.2)
  apply le_trans _ hu
  apply add_le_add
  · simpa only [T,Nat.cast_pow,Nat.cast_ofNat] using hcst T (by unfold T; positivity)
  exact (sum_le_sum (s:=L) (fun k _ => hcst (lastDate q k)
    ((block_bounds q k).1.trans_le (block_bounds q k).2))).trans
      (sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => by positivity))

end Irregular
