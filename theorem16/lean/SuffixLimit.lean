import SuffixAC
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Lacunary

private theorem independent_mean_one {Ω : Type*} {m₁ m₂ m : MeasurableSpace Ω}
    {P : Measure Ω} (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m) (hi : Indep m₁ m₂ P)
    {g : Ω → ℝ} (hg : StronglyMeasurable[m₁] g) (hone : ∫ x, g x ∂P = 1)
    {s : Set Ω} (hs : MeasurableSet[m₂] s) :
    ∫ x in s, g x ∂P = P.real s := by
  let k := s.indicator (fun _ => (1 : ℝ))
  have hk : Measurable[m₂] k := measurable_const.indicator hs
  have hind : IndepFun g k P := indep_of_indep_of_le hi hg.measurable.comap_le hk.comap_le
  have he := hind.integral_mul_eq_mul_integral (hg.mono h₁).aestronglyMeasurable
    (hk.stronglyMeasurable.mono h₂).aestronglyMeasurable
  have hmul : g * k = s.indicator g := by
    funext x
    by_cases hx : x ∈ s <;> simp [k, hx]
  rw [hmul, integral_indicator (h₂ s hs), hone, one_mul] at he
  unfold k at he
  rwa [integral_indicator (h₂ s hs), setIntegral_const, smul_eq_mul, mul_one] at he

private theorem density_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g f : Ω → ℝ} (hg : Integrable g P) (hf : Integrable f P)
    {s : Set Ω} (hgs : ∫ x in s, g x ∂P = P.real s)
    (hfs : ∫ x in s, f x ∂P = Q.real s) :
    Q s - P s ≤ eLpNorm (g - f) 1 P := by
  rw [eLpNorm_sub_comm, eLpNorm_one_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable]
  refine le_trans ?_ ((enorm_integral_le_lintegral_enorm (μ := P.restrict s) (f - g)).trans
    (setLIntegral_le_lintegral _ _))
  simp only [Pi.sub_apply]
  rw [integral_sub hf.integrableOn hg.integrableOn, hfs, hgs, Real.enorm_eq_ofReal_abs]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [measureReal_def, measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Approximate the density by its conditional expectation on the first n
letters. The L¹ approximation error bounds every suffix discrepancy at once. -/
theorem suffix_tv_of_ac {A : Type*} [mA : MeasurableSpace A] (p : Measure A)
    [IsProbabilityMeasure p] {Q : Measure (ℕ → A)} [IsProbabilityMeasure Q]
    (hac : Q ≪ Measure.infinitePi (fun _ : ℕ => p)) :
    Tendsto (fun n : ℕ => eventVariation (Q.map (fun x i => x (n + i)))
      (Measure.infinitePi (fun _ : ℕ => p))) atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => p)
  let m (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → A => x i) mA
  have hm : ∀ i, m i ≤ inferInstanceAs (MeasurableSpace (ℕ → A)) :=
    fun i => measurable_iff_comap_le.1 (measurable_pi_apply i)
  let F : Filtration (Ω := ℕ → A) ℕ MeasurableSpace.pi :=
    ⟨fun n => ⨆ i ∈ Iio n, m i, fun _ _ hab => iSup_le fun i => iSup_le fun hi =>
      le_iSup_of_le i (le_iSup_of_le (lt_of_lt_of_le hi hab) le_rfl),
      fun _ => iSup_le fun i => iSup_le fun _ => hm i⟩
  let f (x : ℕ → A) := (Q.rnDeriv P x).toReal
  have hf : Integrable f P := integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q univ))
  have hfm : StronglyMeasurable[⨆ n, F n] f := by
    apply ((Q.measurable_rnDeriv P).ennreal_toReal.stronglyMeasurable).mono
    exact iSup_le fun i => le_iSup_of_le (i+1) (le_iSup_of_le i
      (le_iSup_of_le (Nat.lt_succ_self i) le_rfl))
  have hlim := hf.tendsto_eLpNorm_condExp (ℱ := F) hfm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  have hind : iIndep m P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p) (X := fun _ a => a) (fun _ => measurable_id)
  have hL : (⨆ i ∈ Ici n, m i) ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → A)) :=
    iSup_le fun i => iSup_le fun _ => hm i
  have hdis : Indep (F n) (⨆ i ∈ Ici n, m i) P := indep_iSup_of_disjoint hm hind
    (show Disjoint (Iio n) (Ici n) from disjoint_left.2 fun i hi hj => (not_lt.mpr (show n ≤ i from hj)) hi)
  have h1 : ∫ x, P[f | F n] x ∂P = 1 := by
    rw [integral_condExp (F.le n)]
    simpa [f, P] using Measure.setIntegral_toReal_rnDeriv hac univ
  let d (x : ℕ → A) (i : ℕ) := x (n + i)
  have hd : Measurable[⨆ i ∈ Ici n, m i] d := by
    refine (@measurable_pi_iff _ _ _ (⨆ i ∈ Ici n, m i) _ _).mpr fun i => ?_
    exact measurable_iff_comap_le.mpr (le_iSup_of_le (n+i)
      (le_iSup_of_le (show n+i ∈ Ici n from Nat.le_add_right _ _) le_rfl))
  have hd' : Measurable d := hd.mono hL le_rfl
  have hP : P.map d = P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => p)
      (f := fun i => n + i) (fun _ _ h' => Nat.add_left_cancel h')
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  change (Q.map d) t - P t ≤ _
  have hPt : P t = P (d ⁻¹' t) := by rw [← Measure.map_apply hd' ht, hP]
  rw [Measure.map_apply hd' ht, hPt]
  exact density_discrepancy integrable_condExp hf
    (independent_mean_one (F.le n) hL hdis stronglyMeasurable_condExp h1 (hd ht))
    (Measure.setIntegral_toReal_rnDeriv hac _)

end Lacunary
