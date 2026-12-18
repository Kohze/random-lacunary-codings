import TotalTransition
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {S : ℕ → Finset ℤ}

theorem incoming_int (S : ℕ → Finset ℤ) (i : ℕ) (x : Scales) (y : Letters A) :
    Integrable (d.incomingTotal S i x y) := by
  apply integrable_finsetSum
  intro w _
  let f := d.profile (extendWord w) i
  have hf : Measurable (f.f x y) := (f.slice y).comp measurable_prodMk_left
  let E := Set.Icc (-d.R i) (d.R i)
  have hE : Integrable (E.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  refine ((f.square x y).add hE).mono' hf.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (f.nonneg _ _ _),Pi.add_apply]
  by_cases he : u ∈ E
  · rw [Set.indicator_of_mem he]
    nlinarith [sq_nonneg (f.f x y u - 1)]
  simp [Set.indicator_of_notMem he,f.support x y u he]

theorem raw_int (hc : d.Covers S) (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (x : Scales) (y : Letters A) : Integrable (d.rawTotal i t x y) := by
  let D := (d.block i).D₀
  let J := Icc (d.s i) t
  have hm : Measurable (d.rawTotal i t x y) := (d.raw_joint hc i t).comp (measurable_prodMk_left (x:=(x,y)))
  refine ((d.incoming_int S i x y).mul_const (D^J.card)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (d.raw_nonneg i ht x y z),d.raw_sum hc,incomingTotal,sum_mul]
  apply sum_le_sum
  intro w _
  have hu := (d.profile (extendWord w) i).nonneg x y z
  have hb (j) (hj : j ∈ J) :=
    (d.block i).hn x z j (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj) (y j)
  have hd : 0 ≤ D :=
    let h := (d.block i).hn x z t ht (y t)
    h.1.trans h.2
  simp only [rawTerm,cutDensity,Set.indicator,through,testLikelihood]
  split
  · apply mul_le_mul_of_nonneg_left _ hu
    rw [← prod_const]
    exact prod_le_prod₀ (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2)
  exact mul_nonneg hu (pow_nonneg hd _)

theorem letter_int (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (x : Scales) (y : Letters A) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun z => f z * (d.block i).L x z t (y t)) := by
  have hm : Measurable (fun z => (d.block i).L x z t (y t)) :=
    ((d.block i).hl t).comp (show Measurable (fun z : ℝ => ((x,z),y t)) by fun_prop)
  refine (hf.norm.mul_const (d.block i).D₀).mono' (hf.1.mul hm.aestronglyMeasurable) ?_
  filter_upwards with z
  have h := (d.block i).hn x z t ht (y t)
  rw [norm_mul,Real.norm_eq_abs ((d.block i).L _ _ _ _),abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

end FilterChain
end Irregular
