import MaskedAC
import Mathlib.Probability.Independence.ZeroOne

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal Topology
noncomputable section
namespace Irregular
variable {A : Type*} [mA : MeasurableSpace A]

/-- Membership modulo Q-null sets at every deletion. Representatives can
depend on the deletion, and E itself need not be Borel. -/
def InCompletedTail (Q : Measure (ℕ → A)) (E : Set (ℕ → A)) : Prop :=
  ∀ n : ℕ, ∃ D : Set (ℕ → A), MeasurableSet D ∧ E =ᵐ[Q] dropLetters n ⁻¹' D

theorem completed_representative (Q : Measure (ℕ → A)) (E : Set (ℕ → A))
    (he : InCompletedTail Q E) :
    ∃ D : Set (ℕ → A), E =ᵐ[Q] D ∧
      MeasurableSet[limsup (fun j : ℕ =>
        MeasurableSpace.comap (fun x : ℕ → A => x j) mA) atTop] D := by
  choose D hd heq using he
  let F := fun n => dropLetters n ⁻¹' D n
  refine ⟨limsup F atTop,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr heq] with x hx
    apply propext
    rw [mem_limsup_iff_frequently_mem]
    constructor
    · intro h
      exact (Eventually.of_forall (fun n => (hx n).mp h)).frequently
    · intro h
      obtain ⟨n,hn⟩ := h.exists
      exact (hx n).mpr hn
  · let m := fun j : ℕ => MeasurableSpace.comap (fun x : ℕ → A => x j) mA
    change MeasurableSet[limsup m atTop] _
    rw [limsup_eq_iInf_iSup_of_nat (u := m), measurableSet_iInf]
    intro k
    let H := fun n : ℕ => if k ≤ n then F n else ∅
    have eq : limsup F atTop = limsup H atTop :=
      limsup_congr ((eventually_ge_atTop k).mono fun n h => (ite_eq_left h).symm)
    rw [eq]
    let M := ⨆ j ≥ k, m j
    apply @MeasurableSet.measurableSet_limsup _ M H
    intro n
    unfold H
    split
    · have h : @Measurable (ℕ → A) (ℕ → A) M MeasurableSpace.pi (dropLetters (A := A) n) := by
        refine (@measurable_pi_iff _ _ _ M _ (dropLetters (A := A) n)).2 ?_
        intro i
        apply measurable_iff_comap_le.mpr
        exact le_iSup_of_le (n+i) (le_iSup_of_le (by omega : k ≤ n+i) le_rfl)
      exact (hd n).preimage h
    · exact @MeasurableSet.empty _ M

theorem tail_trivial_of_ac (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Measure (ℕ → A)) (ha : Q ≪ Measure.infinitePi p)
    (E : Set (ℕ → A)) (he : InCompletedTail Q E) :
    Q E = 0 ∨ Q Eᶜ = 0 := by
  let m := fun j : ℕ => MeasurableSpace.comap (fun x : ℕ → A => x j) mA
  have hle : ∀ i, m i ≤ inferInstanceAs (MeasurableSpace (ℕ → A)) :=
    fun i => measurable_iff_comap_le.mp (measurable_pi_apply i)
  have hind : iIndep m (Measure.infinitePi p) :=
    iIndepFun_infinitePi (P := p) (X := fun _ a => a) (fun _ => measurable_id)
  obtain ⟨D,heq,hd⟩ := completed_representative Q E he
  rcases measure_zero_or_one_of_measurableSet_limsup_atTop hle hind hd with h|h
  · exact Or.inl ((measure_congr heq).trans (ha h))
  · have hm : MeasurableSet D := by
      have hsub : limsup m atTop ≤ inferInstanceAs (MeasurableSpace (ℕ → A)) := by
        rw [limsup_eq_iInf_iSup_of_nat]
        exact iInf_le_of_le 0 (iSup_le fun i => iSup_le fun _ => hle i)
      exact hsub D hd
    right
    rw [measure_congr (show Eᶜ =ᵐ[Q] Dᶜ from heq.mono fun x hx => congrArg Not hx)]
    apply ha
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, h, tsub_self]

theorem masked_tail_zero_one [Countable A] [MeasurableSingletonClass A]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q]
    (hq : ∀ᵐ x ∂Q, x ∈ legal p) (δ : ℕ → ℝ≥0∞)
    (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, ∀ t ∈ measurableCylinders (fun _ : ℕ => A),
       (Q.map (dropLetters n)) t ≤ ((Measure.infinitePi p).map (dropLetters n)) t + δ n)
    (E : Set (ℕ → A)) (he : InCompletedTail Q E) :
    Q E = 0 ∨ Q Eᶜ = 0 :=
  tail_trivial_of_ac p Q (masked_suffix_ac p Q hq δ hd hb) E he

end Irregular
