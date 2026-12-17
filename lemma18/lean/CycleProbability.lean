import CyclePaths
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Real Finset
noncomputable section
namespace Lacunary

/-- All sample paths live on one space. No independence of the clock,
the initial leg or the approximation errors from the maxima is assumed. -/
structure CycleExperiment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : CycleWindow) where
  Y : Ω → ℕ → ℝ
  X : Ω → ℝ → ℝ
  M : ℕ → Ω → ℝ
  t : Ω → ℕ → ℝ
  ym : ∀ j, Measurable (fun ω => Y ω j)
  mm : ∀ i, Measurable (M i)
  indep : iIndepFun M P

namespace CycleExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : CycleWindow} (A : CycleExperiment P G)

def walkEvent (e : ℕ → ℝ) : Set Ω := {ω | G.survives (A.Y ω) e}

omit [IsProbabilityMeasure P] in
theorem walkEvent_measurable (e : ℕ → ℝ) : MeasurableSet (A.walkEvent e) := by
  have eq : A.walkEvent e = ⋂ j, ⋂ _ : G.sample j,
      {ω | A.Y ω j ≤ G.f (log j) + e j} := by
    ext ω
    simp [walkEvent,CycleWindow.survives]
  rw [eq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (A.ym j) measurable_const

def pass (k : ℕ) (u : ℝ) : Set Ω :=
  {ω | ∀ i < k, A.M i ω ≤ G.level i u}

def p (u : ℝ) (i : ℕ) : ℝ := P.real {ω | G.level i u < A.M i ω}

def clockError : Set Ω := {ω | ¬ G.starts (A.t ω)}

/-- This cost includes failure of the approximation, the initial leg
and possible exceptional paths in the cycle representation. -/
def pathError : Set Ω := {ω | ¬ (G.near (A.X ω) (A.Y ω) ∧
  G.peaks (A.t ω) (fun i => A.M i ω) (A.X ω) ∧ G.initial (A.t ω) (A.X ω) ∧
  G.a ≤ A.t ω 0 ∧ Monotone (A.t ω))}

theorem pass_product (k : ℕ) (u : ℝ) :
    P.real (A.pass k u) = ∏ i ∈ range k, (1 - A.p u i) := by
  have eq : A.pass k u = ⋂ i ∈ range k, A.M i ⁻¹' Iic (G.level i u) := by
    ext ω
    simp [pass]
  rw [eq,Measure.real,A.indep.measure_inter_preimage_eq_mul (range k)
    (sets := fun i => Iic (G.level i u)) (fun _ _ => measurableSet_Iic),ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  have hc : A.M i ⁻¹' Iic (G.level i u) = {ω | G.level i u < A.M i ω}ᶜ := by
    ext ω
    simp
  rw [hc]
  exact (measureReal_compl (measurableSet_lt measurable_const (A.mm i))).trans
    (by rw [probReal_univ]; rfl)

/-- Relating a discrete walk event to two unconditional products.
The initial leg and clock exceptions are charged by a union bound. -/
theorem sandwich (e : ℕ → ℝ) (he : ∀ j, G.sample j → |e j| ≤ G.κ)
    {ε : ℝ} (hε : P.real A.clockError + P.real A.pathError ≤ ε) :
    (∏ i ∈ range G.n, (1 - A.p (-G.shift) i)) - ε ≤ P.real (A.walkEvent e) ∧
    P.real (A.walkEvent e) ≤ (∏ i ∈ range G.m, (1 - A.p G.shift i)) + ε := by
  rw [← A.pass_product,← A.pass_product,sub_le_iff_le_add]
  have hw : P.real (A.clockError ∪ A.pathError) ≤ ε :=
    (measureReal_union_le _ _).trans hε
  constructor
  · refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add le_rfl hw))
    intro ω h
    by_cases hc : G.starts (A.t ω)
    · by_cases hx : ω ∈ A.pathError
      · exact Or.inr (Or.inr hx)
      have hr := not_not.mp (show ¬ ¬ _ from hx)
      exact Or.inl (G.outer_implies_walk (A.t ω) (fun i => A.M i ω) (A.X ω)
        (A.Y ω) e he hc hr.1 hr.2.1 hr.2.2.1 h)
    exact Or.inr (Or.inl hc)
  · refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add le_rfl hw))
    intro ω h
    by_cases hc : G.starts (A.t ω)
    · by_cases hx : ω ∈ A.pathError
      · exact Or.inr (Or.inr hx)
      have hr := not_not.mp (show ¬ ¬ _ from hx)
      exact Or.inl (G.walk_implies_inner (A.t ω) (fun i => A.M i ω) (A.X ω)
        (A.Y ω) e he hc hr.1 hr.2.1 hr.2.2.2.1 hr.2.2.2.2 h)
    exact Or.inr (Or.inl hc)

end CycleExperiment
end Lacunary
