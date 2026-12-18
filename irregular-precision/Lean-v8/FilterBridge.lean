import DiscardTail
import JointFilter
import SuffixVariation
import InnovationTail
import CodingReduction

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Irregular

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- A local analytic obligation for one finite observation horizon. The
    common first-step allowance is separated from the summable innovations. -/
def finiteFilter (P Q : Measure Ω) (E : Set Ω) (loss startup C : ℝ) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (L : Ω → ℝ) (H Z : ℕ → Ω → ℝ),
    Integrable L P ∧ Integrable (fun x => L x - H N x) P ∧
    (∀ j ∈ range N, Integrable (Z j) P) ∧
    Q.real E = (∫ x in E, L x ∂P) ∧
    (∀ᵐ x ∂P, H 0 x = 1 ∧ H N x ≤ L x ∧
      ∀ j < N, H (j+1) x ≤ H j x + Z j x) ∧
    (∫ x, L x - H N x ∂P) ≤ loss ∧
    ∀ j ∈ range N, (∫ x, |Z j x| ∂P) ≤
      (if j = 0 then startup else 0) + innovationCost C (k+j)

theorem finite_filter_bound {P Q : Measure Ω} {E : Set Ω}
    {loss startup C : ℝ} {k : ℕ} (hs : 0 ≤ startup) (hc : 0 ≤ C)
    (h : finiteFilter P Q E loss startup C k) :
    TruncationBound P Q E (loss + startup + ∑' i : ℕ, innovationCost C (k+i)) := by
  obtain ⟨N,L,H,Z,hL,hH,hZ,hQ,hp,hl,hi⟩ := h
  refine ⟨N,L,H,Z,hL,hH,hZ,hQ,hp,?_⟩
  have ha := Finset.sum_le_sum hi
  rw [sum_add_distrib,sum_ite_eq'] at ha
  rw [add_assoc]
  exact add_le_add hl (ha.trans (add_le_add (by split <;> first | exact le_rfl | exact hs)
    (innovation_partial hc k N)))

variable [Countable A] [MeasurableSingletonClass A]

def conditionalConclusion (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Measure (ℕ → A)) : Prop :=
  Q ≪ Measure.infinitePi p ∧
  (∀ E, InCompletedTail Q E → Q E = 0 ∨ Q Eᶜ = 0) ∧
  Tendsto (fun n => eventVariation (Q.map (dropLetters n))
    ((Measure.infinitePi p).map (dropLetters n))) atTop (𝓝 0)

theorem filter_from_prefixes (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Resets)
    (F V : Ω → ℕ → ℝ) (hf : ∀ t, Measurable fun ω => F ω t)
    (hv : ∀ t, Measurable fun ω => V ω t)
    (hs : ∀ᵐ ω ∂μ, safePrefixes q (F ω) (V ω))
    (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Kernel B (ℕ → A)) [IsMarkovKernel Q]
    (hq : ∀ᵐ z ∂(ν ⊗ₘ Q), z.2 ∈ legal p)
    {C : ℝ} (hc : 0 ≤ C) (first : ℕ → ℝ)
    (h₀ : ∀ m, 0 ≤ first m) (h₁ : Tendsto first atTop (𝓝 0))
    (hfilter : ∀ᶠ m in atTop, ∀ E, finiteSideEvent E →
      finiteFilter ((ν.prod (Measure.infinitePi p)).map (sideDrop (q.s m)))
        ((ν ⊗ₘ Q).map (sideDrop (q.s m))) E
        (μ.real (discarded q F V m)) (first m) C (q.s m)) :
    ∀ᵐ b ∂ν, conditionalConclusion p (Q b) := by
  let δ := fun m => μ.real (discarded q F V m) + first m +
    ∑' i : ℕ, innovationCost C (q.s m+i)
  have hd : Tendsto δ atTop (𝓝 0) := by
    have h := ((discard_tail μ q F V hf hv hs).add h₁).add
      ((innovation_tail hc).comp q.mono.tendsto_atTop)
    simpa only [zero_add,Function.comp_def,δ] using h
  have h := joint_filter_limit ν p Q hq q.s δ hd
    (hfilter.mono fun m hm E he => finite_filter_bound (h₀ m) hc (hm E he))
  filter_upwards [h] with b hb
  exact ⟨hb.1,hb.2,ac_suffix_variation p (Q b) hb.1⟩

end Irregular
