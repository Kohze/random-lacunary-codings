import TailLaw

open MeasureTheory Filter Real Finset
open scoped ENNReal Topology
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite likelihood calculation. The retained mass starts at one.
    It can lose mass irreversibly at each update. L is the full likelihood,
    H the retained mass, and Z a signed innovation before discarding. -/
def TruncationBound (P Q : Measure Ω) (A : Set Ω) (δ : ℝ) : Prop :=
  ∃ (N : ℕ) (L : Ω → ℝ) (H Z : ℕ → Ω → ℝ),
    Integrable L P ∧ Integrable (fun x => L x - H N x) P ∧
    (∀ j ∈ range N, Integrable (Z j) P) ∧
    Q.real A = (∫ x in A, L x ∂P) ∧
    (∀ᵐ x ∂P, H 0 x = 1 ∧ H N x ≤ L x ∧
      ∀ j < N, H (j+1) x ≤ H j x + Z j x) ∧
    (∫ x, L x - H N x ∂P) + (∑ j ∈ range N, ∫ x, |Z j x| ∂P) ≤ δ

/-- For the one-sided cylinder comparison it suffices to pay for the
    discarded mass once. None of the innovations need be independent. -/
theorem truncation_inequality (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (A : Set Ω) (δ : ℝ) (h : TruncationBound P Q A δ) :
    Q A ≤ P A + ENNReal.ofReal δ := by
  obtain ⟨N,L,H,Z,hL,hR,hZ,hq,hp,hd⟩ := h
  let F := fun x => L x - H N x + ∑ j ∈ range N, |Z j x|
  have hI : Integrable (fun x => ∑ j ∈ range N, |Z j x|) P :=
    integrable_finsetSum _ fun i hi => (hZ i hi).abs
  have hf : Integrable F P := hR.add hI
  have hpos : 0 ≤ᵐ[P] F := by
    filter_upwards [hp] with x hx
    exact add_nonneg (sub_nonneg.mpr hx.2.1) (sum_nonneg fun i _ => abs_nonneg _)
  have hbound : L ≤ᵐ[P] (fun x => (1 : ℝ) + F x) := by
    filter_upwards [hp] with x hx
    have hh (n : ℕ) (hn : n ≤ N) : H n x ≤ 1 + ∑ j ∈ range n, |Z j x| := by
      induction n with
      | zero => simp [hx.1]
      | succ n ih =>
        rw [sum_range_succ, ← add_assoc]
        exact (hx.2.2 n hn).trans (add_le_add (ih (by omega)) (le_abs_self _))
    change L x ≤ 1 + F x
    unfold F
    linarith [hh N le_rfl]
  have htotal : (∫ x, F x ∂P) ≤ δ := by
    unfold F
    rw [integral_add hR hI, integral_finsetSum _ (fun i hi => (hZ i hi).abs)]
    exact hd
  have hreal : Q.real A ≤ P.real A + δ := by
    rw [hq]
    refine (integral_mono_ae hL.integrableOn
      ((integrable_const (1:ℝ)).add hf.integrableOn) (ae_restrict_of_ae hbound)).trans ?_
    rw [integral_add' (integrable_const _) hf.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
    exact add_le_add le_rfl ((setIntegral_le_integral hf hpos).trans htotal)
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q A)]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top P A))) le_rfl))

/-- Conditional endpoint of the masked filter argument. The finite
    certificates may be chosen separately for each cylinder and horizon. -/
theorem filter_limit {A : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (hq : ∀ᵐ x ∂Q, x ∈ legal p) (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, ∀ t ∈ measurableCylinders (fun _ : ℕ => A),
      TruncationBound ((Measure.infinitePi p).map (dropLetters n))
          (Q.map (dropLetters n)) t (δ n)) :
    Q ≪ Measure.infinitePi p ∧
    ∀ E, InCompletedTail Q E → Q E = 0 ∨ Q Eᶜ = 0 := by
  have ht : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hd
  have hm (n : ℕ) : Measurable (dropLetters (A := A) n) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (n+i)
  have ha : Q ≪ Measure.infinitePi p := by
    apply masked_suffix_ac p Q hq _ ht
    intro n t h
    let hp' : IsProbabilityMeasure ((Measure.infinitePi p).map (dropLetters n)) :=
      ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let hq' : IsProbabilityMeasure (Q.map (dropLetters n)) :=
      ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact truncation_inequality _ _ _ _ (hb n t h)
  exact ⟨ha, tail_trivial_of_ac p Q ha⟩

end Irregular
