import FreshReadout

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {κ : Type*}

/-- The response averaged over a single reset bin. A null bin is assigned zero. -/
def binConditional (m : Measure ℝ) (g : ℝ → κ) (R : ℝ → ℝ) (i : κ) : ℝ :=
  (∫ x in {x | g x = i}, R x ∂m) / m.real {x | g x = i}

private theorem bin_square (m : Measure ℝ) [IsProbabilityMeasure m]
    (g : ℝ → κ) (R : ℝ → ℝ) (hr : Integrable R m)
    (hi : Integrable (fun x => R x ^ 2) m) (i : κ) :
    m.real {x | g x = i} * binConditional m g R i ^ 2 ≤
      ∫ x in {x | g x = i}, R x ^ 2 ∂m := by
  let D := {x | g x = i}
  let a := binConditional m g R i
  by_cases hp : m.real D = 0
  · change m.real D * _ ≤ _
    rw [hp,zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  have he : (∫ x in D, R x ∂m) = a * m.real D :=
    (div_mul_cancel₀ _ hp).symm
  have hl : Integrable (fun x => 2*a*R x) (m.restrict D) :=
    hr.integrableOn.const_mul _
  have h : (∫ x in D, 2*a*R x - a^2 ∂m) ≤ ∫ x in D, R x ^ 2 ∂m :=
    integral_mono (hl.sub (integrable_const (a^2))) hi.integrableOn
      (fun x => by dsimp; nlinarith [sq_nonneg (R x - a)])
  rw [integral_sub hl (integrable_const _),integral_const_mul,he,setIntegral_const,
    smul_eq_mul] at h
  change m.real D * a^2 ≤ _
  exact le_trans (le_of_eq (by ring)) h

/-- Averaging the response over the reported bin contracts its square
    integral. Only the finitely many relevant fibers must be measurable. -/
theorem reset_jensen (m : Measure ℝ) [IsProbabilityMeasure m] (T : Finset κ)
    (g : ℝ → κ) (hg : ∀ᵐ x ∂m, g x ∈ T)
    (ht : ∀ i ∈ T, MeasurableSet {x | g x = i})
    (R : ℝ → ℝ) (hr : Measurable R) (hi : Integrable (fun x => R x ^ 2) m) :
    Integrable (fun x => binConditional m g R (g x) ^ 2) m ∧
      (∫ x, binConditional m g R (g x) ^ 2 ∂m) ≤ ∫ x, R x ^ 2 ∂m := by
  let F (i : κ) := binConditional m g R i ^ 2
  let D (i : κ) := {x | g x = i}
  let H (i : κ) := (D i).indicator (fun _ => F i)
  have hh : ∀ i ∈ T, Integrable (H i) m := fun i h => (integrable_const _).indicator (ht i h)
  have hsum : (fun x => ∑ i ∈ T, H i x) =ᵐ[m] fun x => F (g x) := by
    filter_upwards [hg] with x hx
    rw [sum_eq_single_of_mem (g x) hx]
    · exact Set.indicator_of_mem (show x ∈ D (g x) from rfl) _
    intro i _ hn
    exact Set.indicator_of_notMem (show x ∉ D i from Ne.symm hn) _
  refine ⟨(integrable_finsetSum T hh).congr hsum,?_⟩
  have hd : Set.PairwiseDisjoint (↑T) D := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hx hy => hij (Eq.trans (Eq.symm hx) hy)
  have hi' := ((memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hi).integrable one_le_two
  refine (finite_readout m T g hg ht F).trans_le ?_
  refine (sum_le_sum fun i _ => bin_square m g R hi' hi i).trans ?_
  rw [← integral_biUnion_finset T ht hd (fun _ _ => hi.integrableOn)]
  exact setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)

end Irregular
