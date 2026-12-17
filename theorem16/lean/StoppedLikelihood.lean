import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
noncomputable section
namespace Lacunary

variable {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]

/-- Bound a finite-horizon event by telescoping the kept masses and restoring
the discarded mass once. The bounds on the steps need only hold almost surely. -/
theorem stopped_likelihood_bound (F K d : ℕ → Y → ℝ) (k : ℕ) {ε δ : ℝ}
    (hF : Integrable (F k) P) (hK : ∀ j ≤ k, Integrable (K j) P)
    (hd : ∀ j < k, Integrable (d j) P)
    (hzero : K 0 ≤ᵐ[P] fun _ => 1)
    (hstep : ∀ j < k, K (j+1) ≤ᵐ[P] fun y => K j y + d j y)
    (hnonneg : ∀ j < k, 0 ≤ᵐ[P] d j)
    (hle : K k ≤ᵐ[P] F k)
    (hrestore : (∫ y, F k y - K k y ∂P) ≤ ε)
    (hcost : (∑ j ∈ Finset.range k, ∫ y, d j y ∂P) ≤ δ) (s : Set Y) :
    (∫ y in s, F k y ∂P) ≤ P.real s + ε + δ := by
  have kept (j : ℕ) (hj : j ≤ k) :
      (∫ y in s, K j y ∂P) ≤ P.real s + ∑ i ∈ Finset.range j, ∫ y, d i y ∂P := by
    induction j with
    | zero =>
      have h := setIntegral_mono_ae (s := s) (hK 0 hj).integrableOn
        (integrable_const (1 : ℝ)).integrableOn hzero
      simpa only [setIntegral_const, smul_eq_mul, mul_one, Finset.range_zero,
        Finset.sum_empty, add_zero] using h
    | succ j ih =>
      have hj' : j < k := hj
      have hk := hK j hj'.le
      have hi := hd j hj'
      have h := setIntegral_mono_ae (s := s) (hK _ hj).integrableOn
        (hk.add hi).integrableOn (hstep j hj')
      rw [integral_add' hk.integrableOn hi.integrableOn] at h
      rw [Finset.sum_range_succ, ← add_assoc]
      exact h.trans (add_le_add (ih hj'.le) (setIntegral_le_integral hi (hnonneg j hj')))
  have hk := hK k le_rfl
  have hn : 0 ≤ᵐ[P] (fun y => F k y - K k y) := by
    filter_upwards [hle] with y hy using sub_nonneg.mpr hy
  have h := (setIntegral_le_integral (s := s) (hF.sub hk) hn).trans hrestore
  rw [integral_sub' hF.integrableOn hk.integrableOn] at h
  linarith [kept k le_rfl]

variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsProbabilityMeasure σ]

/-- Removing failed source-word pairs can only decrease the word density. -/
theorem stopped_likelihood_le (L : Y × X → ℝ) (hL : Integrable L (P.prod σ))
    (hn : ∀ᵐ z ∂P.prod σ, 0 ≤ L z) {D : Set (Y × X)} (hD : MeasurableSet D) :
    (fun y => ∫ x, Dᶜ.indicator L (y,x) ∂σ) ≤ᵐ[P] fun y => ∫ x, L (y,x) ∂σ := by
  filter_upwards [hL.prod_right_ae, (hL.indicator hD.compl).prod_right_ae,
    Measure.ae_ae_of_ae_prod hn] with y hf hk hy
  refine integral_mono_ae hk hf ?_
  filter_upwards [hy] with x hx
  by_cases he : (y,x) ∈ Dᶜ
  · exact le_of_eq (indicator_of_mem he L)
  · exact (indicator_of_notMem he L).le.trans hx

/-- At a fixed horizon, D records a failed test through that horizon.
The discarded mass integrated against the reference word law equals the
true failure probability. Only the forward joint density is needed. -/
theorem stopped_likelihood_restoration (Q : Measure (Y × X)) (L : Y × X → ℝ)
    (hL : Integrable L (P.prod σ))
    (hQ : ∀ s, MeasurableSet s → Q.real s = ∫ z in s, L z ∂P.prod σ)
    {D : Set (Y × X)} (hD : MeasurableSet D) :
    (∫ y, (∫ x, L (y,x) ∂σ) - (∫ x, Dᶜ.indicator L (y,x) ∂σ) ∂P) = Q.real D := by
  have hK := hL.indicator hD.compl
  rw [integral_sub hL.integral_prod_left hK.integral_prod_left,
    ← integral_prod L hL, ← integral_prod _ hK, integral_indicator hD.compl, hQ D hD]
  exact sub_eq_of_eq_add (integral_add_compl hD hL).symm

end Lacunary
