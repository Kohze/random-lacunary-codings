import LiveRecord

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.FilterChain

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

private def logFactor (i k : ℕ) (z : (Scales × ℝ) × Letters A) :=
  log ((d.block i).L z.1.1 (d.coord i z.1.1 z.1.2) k (z.2 k))

private theorem logFactor_joint (i k : ℕ) : Measurable (d.logFactor i k) :=
  Real.measurable_log.comp (((d.block i).hl k).comp
    (((measurable_fst.comp measurable_fst).prodMk
      ((d.coord_measurable i).comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd)))

private theorem realized_joint (i : ℕ) :
    Measurable fun z : (Scales × ℝ) × Letters A => d.realized (z.1.1,z.2) z.1.2 i := by
  let F := fun j (z : (Scales × ℝ) × Letters A) =>
    (∑ k ∈ Icc (d.s i) j, d.logFactor i k z) - max ((d.block i).V z.1.1 j - (d.block i).G) 0
  have hF (j : ℕ) : Measurable (F j) :=
    (Finset.measurable_fun_sum (Icc (d.s i) j) (fun k _ => d.logFactor_joint i k)).sub
      (((((d.block i).hv j).comp (measurable_fst.comp measurable_fst)).sub measurable_const).max
        measurable_const)
  have hmax : Measurable fun z => (Icc (d.s i) (d.n i)).sup'
      (nonempty_Icc.mpr (d.block i).hsn) (fun j => F j z) := by
    simpa only [← Finset.sup'_apply] using
      (Finset.measurable_sup' (nonempty_Icc.mpr (d.block i).hsn) (fun j _ => hF j))
  have hc : Measurable (fun x : ℝ => ⌈x⌉) := Int.ceil_mono.measurable
  exact hc.comp hmax

private theorem logSafe_joint (i t : ℕ) :
    MeasurableSet {z : (Scales × ℝ) × Letters A |
      d.logSafe (d.realized (z.1.1,z.2) z.1.2) i t (z.1.1,z.2) (d.coord i z.1.1 z.1.2)} := by
  let P := fun z : (Scales × ℝ) × Letters A => historyCharge (d.realized (z.1.1,z.2) z.1.2) i
  have hp : Measurable P :=
    Finset.measurable_fun_sum (range i) fun k _ =>
      ((measurable_of_countable (fun a : ℤ => (a:ℝ))).comp (d.realized_joint k)).max
        measurable_const
  let E := fun j => {z : (Scales × ℝ) × Letters A |
    (∑ k ∈ Icc (d.s i) j, d.logFactor i k z) ≤ budgetCap ((d.block i).V z.1.1) (P z) j}
  have hm (j : ℕ) : MeasurableSet (E j) :=
    measurableSet_le (Finset.measurable_fun_sum _ fun k _ => d.logFactor_joint i k)
      (((((d.block i).hv j).comp (measurable_fst.comp measurable_fst)).sub hp).sub
        measurable_const)
  have he : {z : (Scales × ℝ) × Letters A |
      d.logSafe (d.realized (z.1.1,z.2) z.1.2) i t (z.1.1,z.2) (d.coord i z.1.1 z.1.2)} =
      ⋂ j ∈ Icc (d.s i) t, E j := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,E,logSafe,logFactor,P]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j

/-- Survival through the tested prefix is jointly measurable in the
    multiplier history, initial latent coordinate and letter record. -/
theorem jointLive_measurable (i t : ℕ) : MeasurableSet (d.jointLive i t) := by
  let E := fun k j => {z : (Scales × ℝ) × Letters A |
    d.logSafe (d.realized (z.1.1,z.2) z.1.2) k j (z.1.1,z.2) (d.coord k z.1.1 z.1.2)}
  have he : d.jointLive i t = (⋂ k < i, E k (d.n k)) ∩ E i t := by
    ext z
    simp only [jointLive,live,E,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
  rw [he]
  exact (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    d.logSafe_joint k (d.n k)).inter (d.logSafe_joint i t)

end Irregular.FilterChain
