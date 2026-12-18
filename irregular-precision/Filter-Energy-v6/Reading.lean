import ScalarInnovation
import ResetJensen
import FilterData

open MeasureTheory Finset
noncomputable section
namespace Irregular

/-- A finite report with measurable fibers under the multiplier law. -/
structure Reading (m : Measure ℝ) [IsProbabilityMeasure m] (κ : Type*) where
  T : Finset κ
  g : ℝ → κ
  hg : ∀ x, g x ∈ T
  ht : ∀ i ∈ T, MeasurableSet {x | g x = i}

variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*}

/-- At a revealed multiplier use the actual response. For a reset use
    the average over its report, with value zero on null bins. -/
def readResponse (b : Option (Reading m κ)) (R : ℝ → ℝ) (x : ℝ) :=
  match b with
  | none => R x
  | some d => binConditional m d.g R (d.g x)

theorem read_square (b : Option (Reading m κ)) {R : ℝ → ℝ} (hr : Measurable R)
    (hi : Integrable (fun x => R x ^ 2) m) :
    Integrable (fun x => readResponse b R x ^ 2) m ∧
    (∫ x, readResponse b R x ^ 2 ∂m) ≤ ∫ x, R x ^ 2 ∂m := by
  cases b with
  | none => exact ⟨hi,le_rfl⟩
  | some d => exact reset_jensen m d.T d.g (ae_of_all _ d.hg) d.ht R hr hi

theorem read_measurable (b : Option (Reading m κ)) {Ω : Type*} [MeasurableSpace Ω]
    {R : Ω → ℝ → ℝ} (hr : Measurable (Function.uncurry R)) :
    Measurable fun w : Ω × ℝ => readResponse b (R w.1) w.2 := by
  cases b with
  | none => exact hr
  | some d =>
    let H (i : κ) := {w : Ω × ℝ | d.g w.2 = i}.indicator
      (fun w => binConditional m d.g (R w.1) i)
    have he : (fun w : Ω × ℝ => readResponse (some d) (R w.1) w.2) =
        fun w => ∑ i ∈ d.T, H i w := by
      funext w
      rw [sum_eq_single_of_mem _ (d.hg w.2)]
      · exact (Set.indicator_of_mem (show w ∈ {z : Ω × ℝ | d.g z.2 = d.g w.2} from rfl)
          (fun z => binConditional m d.g (R z.1) (d.g w.2))).symm
      intro i _ hne
      exact Set.indicator_of_notMem (show w ∉ {z : Ω × ℝ | d.g z.2 = i} from Ne.symm hne) _
    rw [he]
    apply Finset.measurable_fun_sum
    intro i hi
    have hm : Measurable fun ω => ∫ x in {x | d.g x = i}, R ω x ∂m :=
      (hr.stronglyMeasurable.integral_prod_right' (ν:=m.restrict {x | d.g x = i})).measurable
    exact ((hm.comp measurable_fst).div_const _).indicator ((d.ht i hi).preimage measurable_snd)

end Irregular
