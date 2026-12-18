import ReadingUnit
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

def nextMass (i t : ℕ) (w : Scales × Letters A) :=
  let f := d.rawTotal i t w.1 w.2
  if t < d.n i then
    ∫ z, f z * (d.block i).L w.1 z (t+1) (w.2 (t+1))
  else
    ∫ z, spread ((d.block i).K w.1) f z * (d.block (i+1)).L w.1 z (t+1) (w.2 (t+1))

def massDelta (i t : ℕ) (w : Scales × Letters A) :=
  d.nextMass i t w - ∫ z, d.rawTotal i t w.1 w.2 z

def Matches (i t : ℕ) (T : Test p q ι t) : Prop :=
  (∃ B, ∀ y v, |T.W y v - 1| ≤ B) ∧
  if t < d.n i then
    T.b = none ∧ T.W = (d.block i).W t
  else
    ∃ (r : Reading (p (t+1)) ι) (ψ : ℝ → ℝ),
      T.b = some r ∧ Measurable ψ ∧ Integrable ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x, x ∉ Set.Icc T.a T.c → ψ x = 0) ∧
      p (t+1) = volume.withDensity (fun x => ENNReal.ofReal (ψ x)) ∧
      (∀ x, (d.block i).K x = logBin ψ (fun j => {v | r.g v = j}) (r.g (x (t+1)))) ∧
      ∀ x z y, (d.block (i+1)).L x z (t+1) y = T.W y (exp ((d.block i).V x t + z))

theorem mass_identification {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) (T : Test p q ι t)
    (h : d.Matches i t T)
    (hi : Integrable (fun z => d.weightedTotal i t z ^ 2) (jointLaw p q)) :
    d.massDelta i t =ᵐ[recordLaw p q] d.innovation i t T.b T.W := by
  obtain ⟨⟨B,hb⟩,h⟩ := h
  have hf (w : Scales × Letters A) : Measurable (d.rawTotal i t w.1 w.2) :=
    (d.raw_joint hc i t).comp measurable_prodMk_left
  have hj : ∀ᵐ w ∂recordLaw p q, Integrable (d.rawTotal i t w.1 w.2) := by
    filter_upwards [(d.section_energy i t hi).1] with w hw
    let E := Set.Icc (-d.R i) (d.R i)
    have hE : Integrable (E.indicator (fun _ => (1:ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
    refine (hw.add hE).mono' (hf w).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,Pi.add_apply]
    by_cases he : u ∈ E
    · rw [Set.indicator_of_mem he]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (d.rawTotal i t w.1 w.2 u + 1)],
        by nlinarith [sq_nonneg (d.rawTotal i t w.1 w.2 u - 1)]⟩
    simp [Set.indicator_of_notMem he,d.raw_support i t w.1 w.2 u he]
  have hw (y) : Measurable (T.W y) := T.hw.comp measurable_prodMk_left
  split_ifs at h with he
  · obtain ⟨h₁,h₂⟩ := h
    have hn := mem_Ico.mpr (And.intro (mem_Icc.mp ht).1 he)
    filter_upwards [hj] with w hwi
    let y := w.2 (t+1)
    let s := (d.block i).V w.1 t
    have hc' := centered_mass hwi (L:=fun u => T.W y (exp (s+u)*w.1 (t+1)))
      (by have := hw y; fun_prop) (fun u => hb _ _)
    simp only [massDelta,nextMass,ite_true,he,(d.block i).hw _ t hn,← h₂,
      innovation,massChange,h₁,readResponse,scalarResponse]
    exact hc'.symm
  obtain ⟨r,ψ,hb',hp,hψ,hp₀,hs,hm,hK,hL⟩ := h
  have hn : ∀ᵐ w ∂recordLaw p q, (p (t+1)).real {v | r.g v = r.g (w.1 (t+1))} ≠ 0 :=
    ((measurePreserving_eval_infinitePi p (t+1)).comp
      (show MeasurePreserving Prod.fst (recordLaw p q) (Measure.infinitePi p) from
        measurePreserving_fst)).quasiMeasurePreserving.ae (reading_nonnull r)
  filter_upwards [hj,hn] with w hwi hx
  let y := w.2 (t+1)
  let s := (d.block i).V w.1 t
  have hg := reading_unit r T.ha hp hp₀ hs hm hx
  rw [← hK w.1] at hg
  obtain ⟨hsp,hse⟩ := spread_mass
    ((d.block i).hkm.comp (measurable_prodMk_left (x:=w.1))) ((d.block i).hk w.1) hg (hf w) hwi
  have hc' := centered_mass hsp (L:=fun u => T.W y (exp (s+u)))
    (by have := hw y; fun_prop) (fun u => hb _ _)
  rw [hse] at hc'
  simp only [massDelta,nextMass,ite_false,he,hL,innovation,massChange,hb']
  rw [reset_identity r T.ha hp hψ hp₀ hs hm (hf w) hwi (hw _) (hb _) _ _,← hK w.1]
  exact hc'.symm

end FilterChain
end Irregular
