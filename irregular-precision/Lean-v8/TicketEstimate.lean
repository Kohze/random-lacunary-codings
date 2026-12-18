import Margins
import Mathlib.Algebra.Order.Floor.Ring

open Finset Real
noncomputable section
namespace Irregular

def slab (V : ℕ → ℝ) (t : ℕ) : ℝ := (⌊V t⌋ : ℤ)

/-- Score lost to deleting or trimming segments, and to changing the scale
    used to label a slab. Dropping a segment also removes its nonnegative fee. -/
theorem retained_estimate (L : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (u : ℕ → ℕ) (F R S V G e : ℕ → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hV : ∀ t, V t ≤ S t + D)
    (hloss : ∀ k ∈ L, F k ≤ R k + e k)
    (hdrop : ∀ k ∈ L, ¬p k → R k = 0) :
    (∑ k ∈ L, F k) - (∑ k ∈ L, max (S (u k) - G k) 0) ≤
      (∑ k ∈ L.filter p, R k) - (∑ k ∈ L.filter p, max (slab V (u k)-G k) 0) +
        ∑ k ∈ L, (e k + D) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  by_cases h : p k
  · rw [ite_eq_left h]
    have he : max (slab V (u k)-G k) 0 ≤ max (S (u k)-G k) 0 + D := by
      apply max_le
      · have hh : slab V (u k) ≤ V (u k) := Int.floor_le _
        linarith only [hh,hV (u k),le_max_left (S (u k)-G k) 0]
      exact add_nonneg (le_max_right _ _) hd
    linarith only [he,hloss k hk]
  rw [ite_eq_right h]
  linarith only [hd,hdrop k hk h,hloss k hk,le_max_right (S (u k)-G k) 0]

theorem ticket_charge (T : Test) (Z : Trace) (L : Finset ℕ) (u : ℕ → ℕ) (t : ℕ)
    (p : ℕ → Prop) [DecidablePred p] (R V e : ℕ → ℝ) (r a b : ℝ)
    {D : ℝ} (hd : 0 ≤ D) (hV : ∀ t, V t ≤ Z.S t + D)
    (hpos : 2*b + Z.S t + (∑ k ∈ L, max (Z.S (u k)-T.G k) 0) <
      Z.f t + ∑ k ∈ L, Z.F k (u k))
    (hloss : ∀ k ∈ L, Z.F k (u k) ≤ R k + e k)
    (hdrop : ∀ k ∈ L, ¬p k → R k = 0) (ht : Z.f t ≤ r+a)
    (hcost : a+D+(∑ k ∈ L, (e k+D)) ≤ b) :
    slab V t + (∑ k ∈ L.filter p, max (slab V (u k)-T.G k) 0) + b <
      r + ∑ k ∈ L.filter p, R k := by
  have h := retained_estimate L p u (fun k => Z.F k (u k)) R Z.S V T.G e hd hV hloss hdrop
  have hh : slab V t ≤ V t := Int.floor_le _
  linarith only [h,hh,hV t,hpos,ht,hcost]

end Irregular
