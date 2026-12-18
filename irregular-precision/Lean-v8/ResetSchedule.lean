import ResetBlocks
import CofiniteIndex

open Filter Real Finset
noncomputable section
namespace Irregular

def lateTests (q : Resets) : Set (Eligible q) :=
  {u | 1 ≤ q.δ * (2:ℝ)^u.val.1}

theorem lateTests_cofinite (q : Resets) : ((lateTests q)ᶜ).Finite := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (1 / q.δ))
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have hlt (u : Eligible q) (hu : u ∈ (lateTests q)ᶜ) : u.val.1 < m := by
    by_contra! ha
    exact hu (by rw [lateTests,Set.mem_ofPred_eq,mul_comm]; exact (div_le_iff₀ q.pos).mp (hm _ ha))
  have hfin : (Set.Iio m ×ˢ Set.Iio ((2:ℕ)^(m+1))).Finite :=
    (Set.finite_Iio m).prod (Set.finite_Iio _)
  apply (hfin.preimage (Set.injOn_of_injective (f := fun u : Eligible q => u.val)
    Subtype.val_injective)).subset
  intro u hu
  have hu' := hlt u hu
  have htest := firstTest_spec q u
  exact ⟨hu', ((q.mono.id_le _).trans htest.1.1).trans_lt
    (htest.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem reset_geometry (q : Resets) (e : ℕ ≃ ↥(lateTests q)) :
    EpochGeometry (fun i => (e i).val.val.1) (fun i => q.s (e i).val.val.2)
      (fun i => firstTest q (e i).val) q.δ := by
  refine ⟨q.pos,q.small,fun i => (firstTest_spec q (e i).val).1.1,
    fun i => (firstTest_spec q (e i).val).2.1,
    fun i => (firstTest_spec q (e i).val).2.2.1,
    fun i => (firstTest_spec q (e i).val).2.2.2,?_⟩
  intro i j he hij
  have hn : (e i).val.val.2 ≠ (e j).val.val.2 := by
    intro h
    exact hij (e.injective (Subtype.ext (Subtype.ext (Prod.ext he h))))
  apply Finset.disjoint_left.mpr
  intro t h1 h2
  obtain ⟨ha,hb⟩ := mem_Icc.mp h1
  obtain ⟨hc,hd⟩ := mem_Icc.mp h2
  rcases lt_or_gt_of_ne hn with h|h
  · exact (not_lt_of_ge hc) ((hb.trans (firstTest_spec q (e i).val).1.2).trans_lt (block_order q h))
  · exact (not_lt_of_ge ha) ((hd.trans (firstTest_spec q (e j).val).1.2).trans_lt (block_order q h))

def resetSchedule (q : Resets) (e : ℕ ≃ ↥(lateTests q)) : WindowSchedule where
  P := fun i => exactCalendar q (e i).val
  epoch := fun i => (e i).val.val.1
  s := fun i => q.s (e i).val.val.2
  t := fun i => firstTest q (e i).val
  n := fun _ => lastDate q
  δ := q.δ
  r := √(1-q.δ)
  geom := reset_geometry q e
  hr := Real.sqrt_nonneg _
  hr' := by
    have h := q.pos
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  profile := fun i => reset_profile q (e i).val
  previous := by
    intro i k hk
    have h := mem_range.mp (mem_filter.mp (show k ∈ longBlocks q (e i).val.val.2 from hk)).1
    exact ⟨(block_bounds q k).1.trans_le (block_bounds q k).2,block_order q h⟩
  first := fun _ _ h => min'_le _ _ h
  enough := fun i => (e i).property

end Irregular
