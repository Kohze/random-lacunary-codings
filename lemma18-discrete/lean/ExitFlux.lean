import WalkState
import StoppedProduct

open Set MeasureTheory ProbabilityTheory Real
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- One exit is charged exactly once. The loss of surviving mass has
the same sign comparison as the potential on first-crossing paths. -/
theorem exit_integral {f : Ω → ℝ} {S T : Set Ω} (hs : MeasurableSet S)
    (ht : MeasurableSet T) (hst : T ⊆ S) (hf : Integrable f P)
    {s a : ℝ} (hc : ∀ᵐ ω ∂P, ω ∈ S \ T → s*(a*f ω - 1) ≤ 0) :
    s*(a*((∫ ω in S, f ω ∂P) - (∫ ω in T, f ω ∂P)) - (P.real S - P.real T)) ≤ 0 := by
  rw [← setIntegral_sdiff ht hf.integrableOn hst, ← measureReal_sdiff hst ht]
  have h : ∫ ω in S \ T, s*(a*f ω - 1) ∂P ≤ 0 :=
    integral_nonpos_of_ae ((ae_restrict_iff' (hs.diff ht)).mpr hc)
  rw [integral_const_mul,integral_sub (hf.integrableOn.const_mul a)
    (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul,mul_one] at h
  exact h

variable (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) (l : ℕ)

def massAt (j : ℕ) := P.real (surviving Z b l j)
def potentialAt (F : ℝ → ℝ) (j : ℕ) :=
  ∫ ω in surviving Z b l j, F (walkState Z j ω) ∂P

/-- Exact finite-horizon reduction for a killed chain. The drift is
tested on the previous survival event, before deleting the new exits. -/
theorem walk_product (F : ℝ → ℝ) (a h ε : ℕ → ℝ) {n : ℕ} (hln : l ≤ n)
    {s B E : ℝ} (hs : |s| = 1) (hB : 0 ≤ B)
    (hz : ∀ i, Measurable (Z i))
    (hi : ∀ j, Integrable (fun ω => F (walkState Z j ω)) P)
    (h₀ : s*(massAt P Z b l l - 1) ≤ E) (hE : 0 ≤ E)
    (hm : ∀ j ∈ Finset.Icc l n, |potentialAt P Z b l F j| ≤ B)
    (ha : ∀ j ∈ Finset.Icc l n, 0 ≤ a j)
    (hh : ∀ j ∈ Finset.Ico l n, 0 ≤ h j ∧ a j*h j ≤ 1)
    (hd : ∀ j ∈ Finset.Ico l n,
      |(∫ ω in surviving Z b l j, F (walkState Z (j+1) ω) ∂P) -
      potentialAt P Z b l F j - h j * massAt P Z b l j| ≤ ε j)
    (hc : ∀ j ∈ Finset.Ico l n, ∀ᵐ ω ∂P, ω ∈ surviving Z b l j →
      b (j+1) < walkState Z (j+1) ω → s*(a j*F (walkState Z (j+1) ω) - 1) ≤ 0) :
    s*(massAt P Z b l n - ∏ j ∈ Finset.Ico l n, (1-a j*h j)) ≤
      E + (a l + a n)*B +
      ∑ j ∈ Finset.Ico l n, (a j*ε j + (|a (j+1)-a j| + (a j)^2*h j)*B) := by
  let out (j : ℕ) := (∫ ω in surviving Z b l j, F (walkState Z (j+1) ω) ∂P) -
    potentialAt P Z b l F (j+1)
  refine stopped_product _ _ _ _ _ out hln hs hB h₀ hE hm ha hh ?_ ?_
  · intro j hj
    unfold out
    rw [add_sub_cancel]
    exact hd j hj
  intro j hj
  have hsub : surviving Z b l (j+1) ⊆ surviving Z b l j := by
    rw [surviving_succ Z b (Nat.le_succ_of_le (Finset.mem_Ico.mp hj).1)]
    exact inter_subset_left
  refine exit_integral P (surviving_measurable Z hz b l j) (surviving_measurable Z hz b l (j+1))
    hsub (hi (j+1)) ?_
  filter_upwards [hc j hj] with ω hω
  intro h
  exact hω h.1 (lt_of_not_ge fun hh' => h.2 (by
    rw [surviving_succ Z b (Nat.le_succ_of_le (Finset.mem_Ico.mp hj).1)]
    exact ⟨h.1,hh'⟩))

end Lacunary
