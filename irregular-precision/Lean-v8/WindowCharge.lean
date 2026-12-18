import MaskedSeries

open MeasureTheory Filter Finset Real
noncomputable section
namespace Irregular

def maskValue (q : Resets) (O : Set ℕ) (I v χ τ : ℝ) (u : Eligible q) (x : ℕ → ℝ) :=
  value (exactCalendar q u).test (walkTrace (exactCalendar q u) (observationCount O)
    I (√v) τ (fun t => χ*t) x)

/-- A bounded set of block numbers contains only finitely many eligible
    pairs, even if the blocks meet very many distinct dyadic epochs. -/
theorem eligible_block_tendsto (q : Resets) :
    Tendsto (fun u : Eligible q => u.val.2) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro m
  rw [eventually_cofinite]
  have hfin : (Set.Iio (q.s m) ×ˢ Set.Iio m).Finite :=
    (Set.finite_Iio _).prod (Set.finite_Iio _)
  apply (hfin.preimage (Set.injOn_of_injective (f := fun u : Eligible q => u.val)
    Subtype.val_injective)).subset
  intro u hu
  have hlt : u.val.2 < m := lt_of_not_ge hu
  have h := firstTest_spec q u
  have he : u.val.1 < 2^u.val.1 := Nat.lt_two_pow_self
  exact ⟨(he.trans_le (h.2.1.trans h.1.2)).trans (block_order q hlt), hlt⟩

/-- The epoch of an eligible date is its integer base-two logarithm.
    In particular, a power of two is in the epoch starting at that date. -/
theorem date_eligible (q : Resets) {i t : ℕ} (hl : q.s i ≤ t) (hu : t ≤ lastDate q i)
    (hd : q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s i) :
    ∃ u : Eligible q, u.val.2 = i ∧ t ∈ eligibleTimes q u.val := by
  have ht := ((block_bounds q i).1.trans_le hl).ne'
  have hm : t ∈ eligibleTimes q (t.log2, i) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩, Nat.log2_self_le ht,
      (Nat.log2_lt ht).mp (Nat.lt_succ_self _), hd⟩
  exact ⟨⟨(t.log2,i),t,hm⟩, rfl, hm⟩

/-- Charge each block's union to its fiber of eligible windows. Distinct
    fibers are disjoint as index sets, even when the events overlap. -/
theorem block_charge (q : Resets) (O : Set ℕ) {I v χ τ : ℝ}
    (hs : Summable (maskedMass q O I v χ τ)) :
    Summable fun i => canonicalWalk.real
      {x | ∃ u : Eligible q, u.val.2 = i ∧ 0 < maskValue q O I v χ τ u x} := by
  classical
  have hfin (i : ℕ) : {u : Eligible q | u.val.2 = i}.Finite := by
    have h := (eligible_block_tendsto q).eventually (eventually_gt_atTop i)
    refine (eventually_cofinite.mp h).subset ?_
    intro u hu
    exact not_lt.mpr (le_of_eq hu)
  let F := fun i => (hfin i).toFinset
  have hF (i : ℕ) (u : Eligible q) : u ∈ F i ↔ u.val.2 = i := (hfin i).mem_toFinset
  let E := fun u => {x | 0 < maskValue q O I v χ τ u x}
  refine summable_of_sum_le (c := ∑' u, maskedMass q O I v χ τ u)
    (fun _ => measureReal_nonneg) ?_
  intro S
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro u hi hj
    exact hij (((hF i u).mp hi).symm.trans ((hF j u).mp hj))
  have hall := hs.sum_le_tsum (S.biUnion F) (fun _ _ => measureReal_nonneg)
  rw [sum_biUnion hdisj] at hall
  refine le_trans (sum_le_sum fun i _ => ?_) hall
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_biUnion_finset_le (F i) E)
  rintro x ⟨u,hu,hx⟩
  exact Set.mem_iUnion₂.mpr ⟨u, (hF i u).mpr hu, hx⟩

end Irregular
