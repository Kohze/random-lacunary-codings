import ObservableComparison
import FiberUpdate
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

abbrev Record (A : Type*) := Scales × Letters A
def reroll (j : ℕ) (w : Record A) (x : ℝ) : Record A := (Function.update w.1 j x,w.2)

theorem reroll_preserves (j : ℕ) :
    MeasurePreserving (Function.uncurry (reroll j)) ((recordLaw p q).prod (p j)) (recordLaw p q) :=
  ((resample_letter p j).prod (MeasurePreserving.id (Measure.infinitePi q))).comp
    (swap_second (Measure.infinitePi p) (Measure.infinitePi q) (p j))

theorem reroll_int (j : ℕ) {G : Record A → ℝ} (hi : Integrable G (recordLaw p q)) :
    (∫ w, G w ∂recordLaw p q) =
      ∫ w, (∫ x, G (reroll j w x) ∂p j) ∂recordLaw p q := by
  have h := reroll_preserves (p:=p) (q:=q) j
  exact ((congrArg (fun ν => ∫ w, G w ∂ν) h.map_eq.symm).trans
    (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hi.1))).trans
      (integral_prod _ (h.integrable_comp_of_integrable hi))

def pairValue (F H : Record A → ℝ → ℝ) (w : Record A) := ∫ u, F w u * H w u

def FiniteMass (F : Record A → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧ (∀ w u, 0 ≤ F w u) ∧
    ∃ M : ℝ, ∀ w, Integrable (F w) ∧ (∫ u, F w u) ≤ M

def BTest (H : Record A → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry H) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ w u, |H w u| ≤ B

theorem FiniteMass.section_int {F : Record A → ℝ → ℝ} (hf : FiniteMass F)
    (w : Record A) : Integrable (F w) := by
  obtain ⟨M,h⟩ := hf.2.2
  exact (h w).1

theorem pair_product_int {F H : Record A → ℝ → ℝ} (hf : FiniteMass F) (hh : BTest H)
    (w : Record A) : Integrable (fun u => F w u * H w u) := by
  obtain ⟨B,_,hb⟩ := hh.2
  have hm : Measurable (H w) := hh.1.comp measurable_prodMk_left
  refine ((hf.section_int w).mul_const B).mono' ((hf.section_int w).1.mul hm.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.2.1 _ _)]
  exact mul_le_mul_of_nonneg_left (hb _ _) (hf.2.1 _ _)

theorem pair_value_int {F H : Record A → ℝ → ℝ} (hf : FiniteMass F) (hh : BTest H) :
    Integrable (pairValue F H) (recordLaw p q) := by
  obtain ⟨M,hm⟩ := hf.2.2
  obtain ⟨B,hB,hb⟩ := hh.2
  have hu : Measurable (pairValue F H) :=
    (hf.1.mul hh.1).stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const (M*B)).mono' hu.aestronglyMeasurable ?_
  filter_upwards with w
  apply le_trans _ (mul_le_mul_of_nonneg_right (hm w).2 hB)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hm w).1.mul_const _) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.2.1 _ _)]
  exact mul_le_mul_of_nonneg_left (hb _ _) (hf.2.1 _ _)

theorem BTest.mul {H G : Record A → ℝ → ℝ} (hh : BTest H) (hg : BTest G) :
    BTest (fun w u => H w u * G w u) := by
  obtain ⟨B,hB,hb⟩ := hh.2
  obtain ⟨C,hC,hc⟩ := hg.2
  refine ⟨hh.1.mul hg.1,B*C,mul_nonneg hB hC,?_⟩
  intro w u
  rw [abs_mul]
  exact mul_le_mul (hb _ _) (hc _ _) (abs_nonneg _) hB

end Irregular
