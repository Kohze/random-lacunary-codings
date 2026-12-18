import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Equation (14), equation (15), and the unrounded optimization behind (16).
    Values indexed by time can be random sample paths or deterministic arrays. -/
open Finset
noncomputable section
namespace Irregular

structure Window where
  times : Finset ℕ
  live : times.Nonempty

def peak (W : Window) (f : ℕ → ℝ) : ℝ := W.times.sup' W.live f

theorem peak_witness (W : Window) (f : ℕ → ℝ) :
    ∃ t ∈ W.times, peak W f = f t := exists_mem_eq_sup' W.live f

theorem le_peak (W : Window) (f : ℕ → ℝ) {t : ℕ} (h : t ∈ W.times) :
    f t ≤ peak W f := le_sup' f h

theorem peak_stable (W : Window) {f g : ℕ → ℝ} {e : ℝ}
    (h : ∀ t ∈ W.times, |f t - g t| ≤ e) :
    |peak W f - peak W g| ≤ e := by
  obtain ⟨i, hi, he⟩ := peak_witness W f
  obtain ⟨j, hj, hg⟩ := peak_witness W g
  rw [abs_sub_le_iff]
  exact ⟨by linarith [(abs_sub_le_iff.mp (h i hi)).1, le_peak W g hi],
    by linarith [(abs_sub_le_iff.mp (h j hj)).2, le_peak W f hj]⟩

/-- The gain from selecting one prefix before applying the option to skip. -/
def net (F S G : ℝ) : ℝ := F - max (S - G) 0

theorem net_eq_min (F S G : ℝ) : net F S G = min F (F - S + G) := by
  unfold net
  rcases le_total S G with h|h
  · rw [max_eq_right (by linarith : S - G ≤ 0), min_eq_left (by linarith), sub_zero]
  · rw [max_eq_left (by linarith : 0 ≤ S - G), min_eq_right (by linarith)]
    linarith

def profit (W : Window) (F S : ℕ → ℝ) (G : ℝ) : ℝ :=
  max (peak W fun t => net (F t) (S t) G) 0

def score (K : Finset ℕ) (W : ℕ → Window) (J : Window)
    (F : ℕ → ℕ → ℝ) (f S G : ℕ → ℝ) : ℝ :=
  (∑ k ∈ K, profit (W k) (F k) S (G k)) + peak J (fun t => f t - S t)

theorem profit_nonneg (W : Window) (F S : ℕ → ℝ) (G : ℝ) :
    0 ≤ profit W F S G := le_max_right _ _

theorem net_le_profit (W : Window) (F S : ℕ → ℝ) (G : ℝ) {u : ℕ} (hu : u ∈ W.times) :
    net (F u) (S u) G ≤ profit W F S G :=
  (le_peak W (fun t => net (F t) (S t) G) hu).trans (le_max_left _ _)

theorem profit_le (W : Window) (F S : ℕ → ℝ) (G a : ℝ) (h : 0 ≤ a)
    (hb : ∀ t ∈ W.times, net (F t) (S t) G ≤ a) :
    profit W F S G ≤ a := max_le (sup'_le W.live _ hb) h

theorem profit_stable (W : Window) {F F' S S' : ℕ → ℝ} {G G' e : ℝ}
    (h : ∀ t ∈ W.times, |F t - F' t| + |(S t - G) - (S' t - G')| ≤ e) :
    |profit W F S G - profit W F' S' G'| ≤ e := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply peak_stable
  intro t ht
  unfold net
  rw [show F t - max (S t - G) 0 - (F' t - max (S' t - G') 0) =
    (F t - F' t) - (max (S t - G) 0 - max (S' t - G') 0) by linarith]
  exact (abs_sub _ _).trans ((add_le_add le_rfl (abs_max_sub_max_le_abs _ _ _)).trans (h t ht))

theorem score_stable (K : Finset ℕ) (W : ℕ → Window) (J : Window)
    {F F' : ℕ → ℕ → ℝ} {f f' S S' G G' e : ℕ → ℝ} {r : ℝ}
    (hb : ∀ k ∈ K, ∀ t ∈ (W k).times,
        |F k t - F' k t| + |(S t - G k) - (S' t - G' k)| ≤ e k)
    (hj : ∀ t ∈ J.times, |(f t - S t) - (f' t - S' t)| ≤ r) :
    |score K W J F f S G - score K W J F' f' S' G'| ≤ (∑ k ∈ K, e k) + r := by
  unfold score
  rw [add_sub_add_comm, ← sum_sub_distrib]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => profit_stable _ (hb k hk)))
    (peak_stable J hj))

/-- Exact optimization over a subset of earlier blocks, a chosen stopping time
in each selected block and a terminal time. No independence assumptions. -/
theorem crossing_iff_selection (K : Finset ℕ) (W : ℕ → Window) (J : Window)
    (F : ℕ → ℕ → ℝ) (f S G : ℕ → ℝ) (b : ℝ) :
    b < score K W J F f S G ↔
    ∃ (L : Finset ℕ) (u : ℕ → ℕ) (t : ℕ), L ⊆ K ∧
      (∀ k ∈ L, u k ∈ (W k).times) ∧ t ∈ J.times ∧
      b + S t + (∑ k ∈ L, max (S (u k) - G k) 0) <
        f t + ∑ k ∈ L, F k (u k) := by
  classical
  let p := fun k => profit (W k) (F k) S (G k)
  constructor
  · intro h
    choose u hu he using fun k =>
      peak_witness (W k) (fun t => net (F k t) (S t) (G k))
    obtain ⟨t, ht, ht'⟩ := peak_witness J (fun j => f j - S j)
    let L := K.filter (fun k => 0 < p k)
    refine ⟨L, u, t, filter_subset _ _, fun k _ => hu k, ht, ?_⟩
    have hs : (∑ k ∈ L, net (F k (u k)) (S (u k)) (G k)) = ∑ k ∈ K, p k := by
      calc
        _ = ∑ k ∈ L, p k := by
          apply sum_congr rfl
          intro k hk
          have hp := (mem_filter.mp hk).2
          unfold p profit at hp ⊢
          rw [he k] at hp ⊢
          apply Eq.symm
          apply max_eq_left
          by_contra! hn
          rw [max_eq_right hn.le] at hp
          exact lt_irrefl _ hp
        _ = _ := sum_subset (filter_subset _ _) (by
          intro k hk hn
          exact le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨hk,hp⟩)))
            (profit_nonneg _ _ _ _))
    change b < (∑ k ∈ K, p k) + peak J (fun j => f j - S j) at h
    rw [ht', ← hs] at h
    unfold net at h
    rw [sum_sub_distrib] at h
    linarith
  · rintro ⟨L,u,t,hL,hu,ht,h⟩
    have hs : (∑ k ∈ L, net (F k (u k)) (S (u k)) (G k)) ≤ ∑ k ∈ K, p k :=
      (sum_le_sum (s := L) (fun k hk => net_le_profit (W k) (F k) S (G k) (hu k hk))).trans
        (sum_le_sum_of_subset_of_nonneg hL fun _ _ _ => profit_nonneg _ _ _ _)
    unfold net at hs
    rw [sum_sub_distrib] at hs
    change b < (∑ k ∈ K, p k) + peak J (fun j => f j - S j)
    linarith [le_peak J (fun j => f j - S j) ht]

end Irregular
