import MatchedMass
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

/-- Pay for the t+1 update at its own date, with a single uniform enlargement. -/
theorem cost_succ {C : ℝ} (hc : 0 ≤ C) (t : ℕ) :
    innovationCost C t ≤ innovationCost (exp 1 * C) (t+1) := by
  have hr := Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α:=ℝ) t)
    (show (0:ℝ) ≤ 1 by norm_num) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  rw [one_rpow] at hr
  have hl : log (2+(t:ℝ)) ≤ log (2+((t:ℝ)+1)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₀ : 0 ≤ log (2+(t:ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) t)])
  have he : C ≤ exp 1 * C := le_mul_of_one_le_left hc (one_le_exp (by norm_num))
  have hs := mul_le_mul he (pow_le_pow_left₀ hl₀ hl 2) (sq_nonneg _) (hc.trans he)
  unfold innovationCost
  rw [Nat.cast_add,Nat.cast_one,mul_comm (exp 1),mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  exact exp_le_exp.mpr (by linarith)

variable [Countable A] [MeasurableSingletonClass A]

theorem delta_bound {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) (T : Test p q ι t)
    (h : d.Matches i t T) {K C : ℝ} (hK : 0 ≤ K)
    (hi : (i:ℝ) ≤ K * log (2+(t:ℝ)))
    (hs : ∀ j < i, ((S j).card:ℝ) ≤ exp (K*log (2+(t:ℝ))))
    (hp : ∀ j < i, d.price j ≤ exp (K*log (2+(t:ℝ))))
    (hE : T.D * exp (d.R i) * d.initial.energy p q ≤ C^2 * exp (C*(log (2+(t:ℝ)))^2))
    (hC : 3*K^2 ≤ C) :
    Integrable (d.massDelta i t) (recordLaw p q) ∧
    (∫ w, |d.massDelta i t w| ∂recordLaw p q) ≤ innovationCost C t ∧
    (∫ w, |d.massDelta i t w| ∂recordLaw p q) ≤ innovationCost (exp 1*C) (t+1) := by
  have he := d.mass_identification hc i ht T h (d.total_decay hc i ht hK hi hs hp).1
  obtain ⟨hu,hv⟩ := d.innovation_bound hc i ht T hK hi hs hp hE hC
  rw [integral_congr_ae (he.mono fun w hw => congrArg abs hw)]
  exact ⟨hu.congr he.symm,hv,hv.trans (cost_succ (le_trans (by positivity) hC) _)⟩

end FilterChain
end Irregular
