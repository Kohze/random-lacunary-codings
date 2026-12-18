import HistoryEnergy
import ResetEnergy
import PairReset

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

structure BandLaw (m : Measure ℝ) where
  a : ℝ
  d : ℝ
  M : ℝ
  ρ : ℝ → ℝ
  ha : 0 < a
  had : a ≤ d
  hr : Measurable ρ
  hi : Integrable ρ
  hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M
  hs : ∀ x, x ∉ Set.Icc a d → ρ x = 0
  hm : m = volume.withDensity (fun x => ENNReal.ofReal (ρ x))

namespace BandLaw
variable {m : Measure ℝ} (l : BandLaw m)

theorem height : 0 ≤ l.M := (l.hb 0).1.trans (l.hb 0).2

theorem support : ∀ᵐ x ∂m, x ∈ Set.Icc l.a l.d := by
  apply (congrArg (fun ν : Measure ℝ => ∀ᵐ x ∂ν, x ∈ Set.Icc l.a l.d) l.hm).mpr
  rw [ae_withDensity_iff l.hr.ennreal_ofReal]
  filter_upwards with x h
  exact Classical.byContradiction fun hn => h (by rw [l.hs x hn,ENNReal.ofReal_zero])

theorem restricted :
    m = (volume.restrict (Set.Ioc l.a l.d)).withDensity (fun x => ENNReal.ofReal (l.ρ x)) := by
  rw [restrict_Ioc_eq_restrict_Icc,← restrict_withDensity measurableSet_Icc,← l.hm]
  exact (Measure.restrict_eq_self_of_ae_mem l.support).symm

theorem weight {s : Set ℝ} (hs : MeasurableSet s) : m.real s = ∫ x in s, l.ρ x := by
  conv_lhs => rw [Measure.real,l.hm]
  rw [withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal
    l.hi.integrableOn (ae_of_all _ (fun x => (l.hb x).1))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x => (l.hb x).1)

def H := max |log l.a| |log l.d|

theorem H_nonneg : 0 ≤ l.H := (abs_nonneg _).trans (le_max_left _ _)

theorem positive : ∀ᵐ x ∂m, 0 < x ∧ |log x| ≤ l.H := by
  filter_upwards [l.support] with x h
  have ha := l.ha.trans_le h.1
  refine ⟨ha,abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (log_le_log l.ha h.1))
  exact (log_le_log ha h.2).trans ((le_abs_self _).trans (le_max_right _ _))

variable [IsProbabilityMeasure m]

theorem unit : (∫ x, l.ρ x) = 1 := by
  simpa using (l.weight MeasurableSet.univ).symm

def report {κ : Type*} (r : Reading m κ) : Report m κ where
  readout := r
  a := l.a
  b := l.d
  ψ := l.ρ
  ha := l.ha
  hp := l.hr
  hi := l.hi
  hn := fun x => (l.hb x).1
  hs := l.hs
  hm := l.hm

end BandLaw
end Irregular
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
variable {m : Measure ℝ} (l : BandLaw m)

def input (D : Set ℝ) (u : ℝ) : ℂ :=
  ((exp ⁻¹' D).indicator (logDensity l.ρ) u : ℝ)

theorem input_square {D : Set ℝ} (hD : MeasurableSet D) :
    Measurable (l.input D) ∧ Integrable (fun u => ‖l.input D u‖^2) ∧
    (∀ u, u ∉ Set.Icc (-l.H) l.H → l.input D u = 0) ∧
    (∫ u, ‖l.input D u‖^2) ≤ l.d*l.M*m.real D := by
  let f := (exp ⁻¹' D).indicator (logDensity l.ρ)
  have hd := hD.preimage Real.measurable_exp
  have hi : Integrable f := (logDensity_integrable l.hi).indicator hd
  have he (u : ℝ) : ‖l.input D u‖^2 = f u ^ 2 := by
    rw [input,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hb (u : ℝ) : f u ^ 2 ≤ l.d*l.M*f u := by
    by_cases h : u ∈ exp ⁻¹' D
    · simp only [f,Set.indicator_of_mem h,sq]
      have hu := logDensity_bounds l.ha l.had l.hb l.hs u
      exact mul_le_mul_of_nonneg_right hu.2 hu.1
    simp [f,h]
  have hj : Integrable (fun u => f u ^ 2) := by
    refine (hi.const_mul (l.d*l.M)).mono' (hi.1.pow 2) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb u
  simp only [he]
  refine ⟨Complex.measurable_ofReal.comp ((logDensity_measurable l.hr).indicator hd),hj,?_,?_⟩
  · intro u hu
    have hv : exp u ∉ Set.Icc l.a l.d := by
      rintro ⟨h,h'⟩
      have hl := log_le_log l.ha h
      have hr := log_le_log (exp_pos u) h'
      rw [log_exp] at hl hr
      exact hu ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
        hr.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    by_cases h : u ∈ exp ⁻¹' D <;> simp [input,h,logDensity,l.hs (exp u) hv]
  have h := integral_mono hj (hi.const_mul (l.d*l.M)) hb
  rw [integral_const_mul,show (∫ u, f u) = m.real D from
    (integral_indicator hd).trans ((log_bin_mass l.ha l.hs hD).trans (l.weight hD).symm)] at h
  exact h

def discrepancy (D : Set ℝ) (h : ℝ → ℂ) (s x : ℝ) :=
  ‖∫ u, logSignal (l.input D) h s x u‖

theorem bin_error {D : Set ℝ} (hD : MeasurableSet D)
    {h : ℝ → ℂ} {C : ℝ} (ho : OscillationBound l.a l.d l.ρ h C) (s : ℝ) :
    IntegrableOn (fun x => l.ρ x * (l.discrepancy D h s x)^2) (Set.Ioc l.a l.d) ∧
    (∫ x in Set.Ioc l.a l.d, l.ρ x * (l.discrepancy D h s x)^2) ≤
      C * exp l.H * exp (-s) * (l.d*l.M*m.real D) := by
  obtain ⟨hm,hi,hz,he⟩ := l.input_square hD
  obtain ⟨_,hj,hk⟩ := ho.2 _ s _ hm hi hz
  exact ⟨hj,hk.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg ho.1 (exp_pos _).le) (exp_pos _).le))⟩

end Irregular.BandLaw
end

open MeasureTheory Real Finset ProbabilityTheory
noncomputable section
namespace Irregular.BandLaw
variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

private theorem weighted_error {a d A : ℝ} {ρ f : ℝ → ℝ}
    (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : m = (volume.restrict (Set.Ioc a d)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hf : Measurable f) (hi : IntegrableOn (fun x => ρ x*f x^2) (Set.Ioc a d))
    (he : (∫ x in Set.Ioc a d, ρ x*f x^2) ≤ A) :
    Integrable f m ∧ (∫ x, f x ∂m)^2 ≤ A := by
  have hfin : ∀ᵐ x ∂volume.restrict (Set.Ioc a d), ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ht : Integrable (fun x => f x^2) m ∧ (∫ x, f x^2 ∂m) ≤ A := by
    rw [hm,integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal hfin,
      integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    exact ⟨hi,he⟩
  have h₂ : MemLp f 2 m := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ht.1
  exact ⟨h₂.integrable (by norm_num),le_trans
    (sub_nonneg.mp ((variance_eq_sub h₂) ▸ variance_nonneg _ _)) ht.2⟩

variable {h : ℝ → ℂ} {C : ℝ}

theorem first_moment {D : Set ℝ} (hD : MeasurableSet D) (hh : Measurable h)
    (ho : OscillationBound l.a l.d l.ρ h C) (s : ℝ) :
    Integrable (l.discrepancy D h s) m ∧
    (∫ x, l.discrepancy D h s x ∂m)^2 ≤
      C * exp l.H * exp (-s) * (l.d*l.M*m.real D) := by
  have hf := (l.input_square hD).1
  have hj : Measurable fun z : ℝ × ℝ => logSignal (l.input D) h s z.1 z.2 := by
    unfold logSignal
    fun_prop
  have he := l.bin_error hD ho s
  exact weighted_error l.hr (fun x => (l.hb x).1) l.restricted
    hj.stronglyMeasurable.integral_prod_right'.measurable.norm he.1 he.2

theorem total_error {ι : Type*} (T : Finset ι) (D : ι → Set ℝ)
    (hD : ∀ i ∈ T, MeasurableSet (D i)) (hd : Set.PairwiseDisjoint (↑T) D)
    (hh : Measurable h) (ho : OscillationBound l.a l.d l.ρ h C) (s : ℝ) :
    (∫ x, ∑ i ∈ T, l.discrepancy (D i) h s x ∂m)^2 ≤
      T.card * (C * exp l.H * exp (-s) * (l.d*l.M)) := by
  have he (i) (hi : i ∈ T) := l.first_moment (hD i hi) hh ho s
  rw [integral_finsetSum _ (fun i hi => (he i hi).1)]
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => ∫ x, l.discrepancy (D i) h s x ∂m)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply (sum_le_sum fun i hi => (he i hi).2).trans
  rw [← mul_sum,← mul_sum,← measureReal_biUnion_finset hd hD]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (mul_nonneg (l.ha.le.trans l.had) l.height) measureReal_le_one)
    (mul_nonneg (mul_nonneg ho.1 (exp_pos _).le) (exp_pos _).le)

end Irregular.BandLaw
end

open MeasureTheory Real Finset
noncomputable section
namespace Irregular.BandLaw
open scoped Classical
variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

def indicatorWave {I : Type*} (label : ℝ → I) (i : I) (p : ℝ) (x : ℝ) : ℂ :=
  ((if label (Int.fract x) = i then 1 else 0 : ℝ) - p : ℝ)

/-- The unnormalized discrepancy summed over any finite disjoint bins.
The constant is uniform in the bins, their number and the incoming scale. -/
theorem label_discrepancy {I : Type*} [Fintype I] {a b : I → ℝ} {label : ℝ → I}
    (part : LabelPartition univ a b label)
    (cuts : ∀ i ∈ (univ : Finset I), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (i : I) {κ : Type*} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : Finset κ) (D : κ → Set ℝ),
      (∀ j ∈ T, MeasurableSet (D j)) → Set.PairwiseDisjoint (↑T) D → ∀ s : ℝ,
      (∫ x, ∑ j ∈ T, l.discrepancy (D j) (indicatorWave label i (b i-a i)) s x ∂m)^2 ≤
        T.card * K * exp (-s) := by
  let W := fun j : I => (if j = i then (1:ℝ) else 0) + (1-(b i-a i))
  have hw : ∑ j, (b j-a j)*W j = 1 := by
    simp only [W,mul_add,sum_add_distrib,← sum_mul,partition_length part cuts]
    simp [mul_ite]
  let C := modeCost (∑ j, ‖channelCenter W 1 j‖ / π) l.M
  have he : (fun x => ((W (label (Int.fract x))/1-1 : ℝ) : ℂ)) =
      indicatorWave label i (b i-a i) := by
    funext x
    unfold indicatorWave W
    rw [div_one]
    congr 1
    ring
  have ho := label_oscillation l.ha l.had l.height l.hr (ae_of_all _ l.hb)
    part cuts W zero_lt_one hw
  have hh := label_likelihood_measurable part W 1
  rw [he] at ho hh
  refine ⟨C * exp l.H * (l.d*l.M),mul_nonneg (mul_nonneg ho.1 (exp_pos _).le)
    (mul_nonneg (l.ha.le.trans l.had) l.height),?_⟩
  intro T D hD hd s
  apply (l.total_error T D hD hd hh ho s).trans_eq
  change (T.card:ℝ) * (C * exp l.H * exp (-s) * (l.d*l.M)) = _
  ring

end Irregular.BandLaw
end

#print axioms Irregular.BandLaw.height
#print axioms Irregular.BandLaw.support
#print axioms Irregular.BandLaw.restricted
#print axioms Irregular.BandLaw.weight
#print axioms Irregular.BandLaw.H_nonneg
#print axioms Irregular.BandLaw.positive
#print axioms Irregular.BandLaw.unit
#print axioms Irregular.BandLaw.input_square
#print axioms Irregular.BandLaw.bin_error
#print axioms Irregular.BandLaw.first_moment
#print axioms Irregular.BandLaw.total_error
#print axioms Irregular.BandLaw.label_discrepancy
