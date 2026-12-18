import Mathlib.Probability.StrongLaw

/-! Countable separation by finite candidate likelihood tests.
The candidates and their log penalties may vary at each time. -/
open MeasureTheory Filter Real Set
noncomputable section
namespace Irregular

variable {Ω ι : Type*} [MeasurableSpace Ω]

def likelihoodHit (S : ℕ → Finset ι) (L : ℕ → ι → Ω → ℝ) (b : ℕ → ι → ℝ)
    (n : ℕ) : Set Ω :=
  ⋃ i ∈ S n, {x | exp (b n i) ≤ L n i x}

/-- A reference law with individual expected likelihood at most one sees
only finitely many successes when the total exponential budget is finite. -/
theorem likelihood_reference_null (P : Measure Ω) [IsFiniteMeasure P]
    (S : ℕ → Finset ι) (L : ℕ → ι → Ω → ℝ) (b : ℕ → ι → ℝ)
    (hn : ∀ n, ∀ i ∈ S n, 0 ≤ᵐ[P] L n i)
    (hi : ∀ n, ∀ i ∈ S n, Integrable (L n i) P)
    (he : ∀ n, ∀ i ∈ S n, (∫ x, L n i x ∂P) ≤ 1)
    (hb : Summable fun n => ∑ i ∈ S n, exp (-(b n i))) :
    P (limsup (likelihoodHit S L b) atTop) = 0 := by
  have hs : Summable fun n => P.real (likelihoodHit S L b n) := by
    apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ hb
    intro n
    unfold likelihoodHit
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
    intro i h
    have bound := (mul_meas_ge_le_integral_of_nonneg (hn n i h) (hi n i h)
      (exp (b n i))).trans (he n i h)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
    exact bound
  apply measure_limsup_atTop_eq_zero
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    hs.tsum_ofReal_ne_top

/-- The actual separating set is the limsup of the success sets. -/
theorem likelihood_singular (P Q : Measure Ω) [IsFiniteMeasure P]
    (S : ℕ → Finset ι) (L : ℕ → ι → Ω → ℝ) (b : ℕ → ι → ℝ)
    (hm : ∀ n, ∀ i ∈ S n, Measurable (L n i))
    (hn : ∀ n, ∀ i ∈ S n, 0 ≤ᵐ[P] L n i)
    (hi : ∀ n, ∀ i ∈ S n, Integrable (L n i) P)
    (he : ∀ n, ∀ i ∈ S n, (∫ x, L n i x ∂P) ≤ 1)
    (hb : Summable fun n => ∑ i ∈ S n, exp (-(b n i)))
    (hq : ∀ᵐ x ∂Q, ∃ᶠ n in atTop, ∃ i ∈ S n, exp (b n i) ≤ L n i x) :
    P ⟂ₘ Q := by
  have hE (n : ℕ) : MeasurableSet (likelihoodHit S L b n) :=
    (S n).measurableSet_biUnion fun i h => measurableSet_le measurable_const (hm n i h)
  refine ⟨_, MeasurableSet.measurableSet_limsup hE,
    likelihood_reference_null P S L b hn hi he hb, ?_⟩
  change Q {x | x ∉ limsup (likelihoodHit S L b) atTop} = 0
  rw [← ae_iff]
  filter_upwards [hq] with x hx
  apply mem_limsup_iff_frequently_mem.mpr
  apply hx.mp
  filter_upwards with n hn
  obtain ⟨i,hi,hv⟩ := hn
  exact mem_iUnion₂.mpr ⟨i,hi,hv⟩

/-- Any suffix observation map which eventually determines the success events
retains the separation. The event index need not be the physical output time. -/
theorem likelihood_suffix_singular {Y : Type*} [mY : MeasurableSpace Y]
    (P Q : Measure Ω) [IsFiniteMeasure P] (f : Ω → Y) (hf : Measurable f)
    (S : ℕ → Finset ι) (L : ℕ → ι → Ω → ℝ) (b : ℕ → ι → ℝ)
    (hobs : ∀ᶠ n in atTop, MeasurableSet[MeasurableSpace.comap f mY] (likelihoodHit S L b n))
    (hn : ∀ n, ∀ i ∈ S n, 0 ≤ᵐ[P] L n i)
    (hi : ∀ n, ∀ i ∈ S n, Integrable (L n i) P)
    (he : ∀ n, ∀ i ∈ S n, (∫ x, L n i x ∂P) ≤ 1)
    (hb : Summable fun n => ∑ i ∈ S n, exp (-(b n i)))
    (hq : ∀ᵐ x ∂Q, ∃ᶠ n in atTop, ∃ i ∈ S n, exp (b n i) ≤ L n i x) :
    P.map f ⟂ₘ Q.map f := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hobs
  let E := likelihoodHit S L b
  let F (n : ℕ) := if a ≤ n then E n else ∅
  have hF (n : ℕ) : MeasurableSet[MeasurableSpace.comap f mY] (F n) := by
    unfold F
    split
    · exact ha n ‹_›
    · exact @MeasurableSet.empty Ω (MeasurableSpace.comap f mY)
  have heq : limsup E atTop = limsup F atTop :=
    limsup_congr ((eventually_ge_atTop a).mono fun n h => (ite_eq_left h).symm)
  have hlim : MeasurableSet[MeasurableSpace.comap f mY] (limsup E atTop) := by
    rw [heq]
    exact @MeasurableSet.measurableSet_limsup Ω (MeasurableSpace.comap f mY) F hF
  obtain ⟨A,hA,hpre⟩ := MeasurableSpace.measurableSet_comap.mp hlim
  refine ⟨A,hA,?_,?_⟩
  · rw [Measure.map_apply hf hA, hpre]
    exact likelihood_reference_null P S L b hn hi he hb
  · rw [Measure.map_apply hf hA.compl, preimage_compl, hpre]
    change Q {x | x ∉ limsup E atTop} = 0
    rw [← ae_iff]
    filter_upwards [hq] with x hx
    apply mem_limsup_iff_frequently_mem.mpr
    apply hx.mp
    filter_upwards with n hn
    obtain ⟨i,hi,hv⟩ := hn
    exact mem_iUnion₂.mpr ⟨i,hi,hv⟩


/-- An entropy allowance is charged twice, once for discrete choices and
once for the net of candidates at fixed discrete choices. The log size D
can vary arbitrarily by choice. -/
theorem likelihood_budget_of_counts {κ : Type*} (J : ℕ → Finset κ)
    (S : ℕ → κ → Finset ι) (D : ℕ → κ → ℝ) (a m : ℕ → ℝ)
    (hj : ∀ n, ((J n).card : ℝ) ≤ exp (a n))
    (hc : ∀ n, ∀ j ∈ J n, ((S n j).card : ℝ) ≤ exp (D n j + a n))
    (hs : Summable fun n => exp (2 * a n - m n)) :
    Summable fun n => ∑ i ∈ (J n).sigma (S n), exp (-(D n i.1 + m n)) := by
  apply Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le) _ hs
  intro n
  rw [Finset.sum_sigma]
  calc
    _ ≤ ∑ _j ∈ J n, exp (a n - m n) := by
      apply Finset.sum_le_sum
      intro j h
      simp only [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hc n j h) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    _ ≤ exp (2 * a n - m n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hj n) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring

end Irregular
