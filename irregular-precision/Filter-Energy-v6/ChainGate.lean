import PairValue
import ProfileMass
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

def entering (r : ℕ → ℤ) (i : ℕ) (w : Record A) := (d.profile r i).f w.1 w.2

def gate (r : ℕ → ℤ) (i t : ℕ) (w : Record A) (u : ℝ) :=
  cutDensity (fun _ => 1) ((d.block i).L w.1) (d.s i) t
    (budgetCap ((d.block i).V w.1) (historyCharge r i)) (u,w.2)

def selected (r : ℕ → ℤ) (i : ℕ) (w : Record A) (u : ℝ) :=
  classOutput (fun _ => 1) ((d.block i).L w.1) (d.s i) (d.n i)
    ((d.block i).V w.1) (historyCharge r i)
    (finalClass ((d.block i).L w.1) (d.block i).hsn ((d.block i).V w.1) (d.block i).G (r i)) w.2 u

def outgoing (r : ℕ → ℤ) (i : ℕ) (w : Record A) (u : ℝ) :=
  d.entering r i w u * d.selected r i w u

theorem entering_mass (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) : FiniteMass (d.entering r i) :=
  ⟨(d.profile r i).joint.comp (show Measurable (fun z : Record A × ℝ =>
      ((z.1.1,z.2),z.1.2)) by fun_prop),
    fun w => (d.profile r i).nonneg _ _,_, fun w => d.profile_mass hm r i w.1 w.2⟩

theorem gate_measurable (r : ℕ → ℤ) (i t : ℕ) :
    Measurable (Function.uncurry (d.gate r i t)) := by
  have hb (j : ℕ) : Measurable fun x => budgetCap ((d.block i).V x) (historyCharge r i) j :=
    (((d.block i).hv j).sub measurable_const).sub measurable_const
  exact (class_cut_measurable (f:=fun (_ : Scales) (_ : ℝ) => (1:ℝ))
    measurable_const (d.block i).hl hb (d.s i) t)

theorem gate_bound (r : ℕ → ℤ) (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) :
    BTest (d.gate r i t) := by
  let J := Icc (d.s i) t
  refine ⟨d.gate_measurable r i t, |(d.block i).D₀ ^ J.card|, abs_nonneg _,?_⟩
  intro w u
  have hh (j) (hj : j ∈ J) :=
    (d.block i).hn w.1 u j (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj) (w.2 j)
  simp only [gate,cutDensity,Set.indicator,through,testLikelihood,one_mul]
  split
  · rw [abs_of_nonneg (prod_nonneg fun j hj => (hh j hj).1)]
    apply le_trans _ (le_abs_self _)
    rw [← prod_const]
    exact prod_le_prod₀ (fun j hj => (hh j hj).1) (fun j hj => (hh j hj).2)
  simp

theorem selected_bound (r : ℕ → ℤ) (i : ℕ) : BTest (d.selected r i) := by
  have ht := mem_Icc.mpr (And.intro (d.block i).hsn le_rfl)
  obtain ⟨h,B,hB,hb⟩ := d.gate_bound r i ht
  have he := terminal_measurable (d.block i).hsn (r i) (d.block i).G (d.block i).hl (d.block i).hv
  refine ⟨?_,B,hB,?_⟩
  · exact h.indicator he
  intro w u
  specialize hb w u
  unfold selected classOutput
  simp only [Set.indicator]
  split
  · exact hb
  simpa using hB

theorem outgoing_eq (r : ℕ → ℤ) (i : ℕ) (w : Record A) :
    d.outgoing r i w =
      classOutput ((d.profile r i).f w.1 w.2) ((d.block i).L w.1) (d.s i) (d.n i)
        ((d.block i).V w.1) (historyCharge r i)
        (finalClass ((d.block i).L w.1) (d.block i).hsn ((d.block i).V w.1)
          (d.block i).G (r i)) w.2 := by
  funext u
  simp only [outgoing,entering,selected,classOutput,cutDensity,Set.indicator]
  split_ifs <;> simp

theorem outgoing_mass (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) : FiniteMass (d.outgoing r i) := by
  refine ⟨(d.entering_mass hm r i).1.mul (d.selected_bound r i).1,?_,?_,?_⟩
  · intro w u
    rw [d.outgoing_eq]
    apply Set.indicator_nonneg
    intro v _
    exact cut_nonneg _ _ _ ((d.profile r i).nonneg _ _)
      (fun u j hj a => ((d.block i).hn w.1 u j hj a).1) v
  · exact (∏ j ∈ range i, (d.block j).D₀ ^ (Icc (d.s j) (d.n j)).card) *
      (d.block i).D₀ ^ (Icc (d.s i) (d.n i)).card
  intro w
  rw [d.outgoing_eq]
  exact d.terminal_mass hm r i w.1 w.2

end FilterChain
end Irregular
