import ProfileCover
import BudgetEnergy
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


namespace FilterChain
variable (d : FilterChain p q κ)

def historyTerm (i t : ℕ) (w : Fin i → ℤ) :=
  (d.block i).budgetWeighted (d.profile (extendWord w) i) (historyCharge (extendWord w) i) t

def weightedTotal (i t : ℕ) (z : (Scales × ℝ) × Letters A) :=
  ∑' w : Fin i → ℤ, d.historyTerm i t w z

def costEnvelope (i t : ℕ) :=
  exp (-(t:ℝ)^(1/3:ℝ)) * (∏ j ∈ range i, d.price j) * d.initial.energy p q

theorem historyTerm_zero {S : ℕ → Finset ℤ} (hc : d.Covers S) (i t : ℕ)
    (w : Fin i → ℤ) (hw : w ∉ classWords i S) (z : (Scales × ℝ) × Letters A) :
    d.historyTerm i t w z = 0 := by
  simp [historyTerm,FilterBlock.budgetWeighted,cutDensity,Set.indicator,
    d.profile_outside hc w hw]

theorem weightedTotal_eq {S : ℕ → Finset ℤ} (hc : d.Covers S) (i t : ℕ) :
    d.weightedTotal i t = fun z => ∑ w ∈ classWords i S, d.historyTerm i t w z := by
  funext z
  exact tsum_eq_sum fun w hw => d.historyTerm_zero hc i t w hw z

theorem historyTerm_measurable (i t : ℕ) (w : Fin i → ℤ) :
    Measurable (d.historyTerm i t w) :=
  (d.block i).budgetWeighted_measurable _ _ t

theorem costEnvelope_nonneg (i t : ℕ) : 0 ≤ d.costEnvelope i t :=
  mul_nonneg (mul_nonneg (exp_pos _).le (prod_nonneg (fun j _ => d.price_nonneg j)))
    (Incoming.energy_nonneg _)

variable [Countable A] [MeasurableSingletonClass A]

/-- The signed integer history is arbitrary. Its entire positive charge
    cancels exactly against the current budget cap. -/
theorem historyTerm_bound (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (w : Fin i → ℤ) :
    Integrable (fun z => d.historyTerm i t w z ^ 2) (jointLaw p q) ∧
    (∫ z, d.historyTerm i t w z ^ 2 ∂jointLaw p q) ≤ d.costEnvelope i t := by
  let r := extendWord w
  obtain ⟨hi,he⟩ := d.profile_bound r i
  obtain ⟨hj,hb⟩ := (d.block i).budget_energy (d.profile r i) (historyCharge r i) ht hi
  refine ⟨hj,hb.trans ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_)⟩
  unfold costEnvelope
  rw [← mul_assoc,← mul_assoc,← exp_add]
  congr 3
  ring

/-- All histories are summed, including the empty history at i = 0.
    The finite cover only enters the bound, never the definition. -/
theorem total_bound {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) :
    Integrable (fun z => d.weightedTotal i t z ^ 2) (jointLaw p q) ∧
    (∫ z, d.weightedTotal i t z ^ 2 ∂jointLaw p q) ≤
      ((∏ j ∈ range i, (S j).card : ℕ):ℝ)^2 * d.costEnvelope i t := by
  rw [d.weightedTotal_eq hc,← classWords_card]
  exact class_sum_bound (jointLaw p q) (classWords i S) (d.historyTerm i t)
    (d.costEnvelope_nonneg i t) (fun w _ => d.historyTerm_measurable i t w)
    (fun w _ => (d.historyTerm_bound i ht w).1) (fun w _ => (d.historyTerm_bound i ht w).2)

end FilterChain
end Irregular
