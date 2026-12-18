import SectionEnergy
import EnergyDecay
import MassChange
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

def innovation (i t : ℕ) (b : Option (Reading (p (t+1)) ι)) (W : A → ℝ → ℝ)
    (w : Scales × Letters A) :=
  massChange b (d.rawTotal i t w.1 w.2) W ((d.block i).V w.1 t) (w.1 (t+1)) (w.2 (t+1))

theorem innovation_measurable {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i t : ℕ) (b : Option (Reading (p (t+1)) ι))
    {W : A → ℝ → ℝ} (hw : Measurable (Function.uncurry W)) :
    Measurable (d.innovation i t b W) :=
  change_measurable b (F:=fun w : Scales × Letters A => d.rawTotal i t w.1 w.2)
    (d.raw_joint hc i t) hw (((d.block i).hv t).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_fst) ((measurable_pi_apply _).comp measurable_snd)

theorem innovation_refresh (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (b : Option (Reading (p (t+1)) ι)) (W : A → ℝ → ℝ)
    (w : Scales × Letters A) (z : ℝ × A) :
    d.innovation i t b W (Function.update w.1 (t+1) z.1,Function.update w.2 (t+1) z.2) =
      massChange b (d.rawTotal i t w.1 w.2) W ((d.block i).V w.1 t) z.1 z.2 := by
  have hx : ∀ j, j ≤ t → Function.update w.1 (t+1) z.1 j = w.1 j :=
    fun j hj => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) _ _
  have hy : ∀ j, j ≤ t → Function.update w.2 (t+1) z.2 j = w.2 j :=
    fun j hj => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) _ _
  simp only [innovation,d.raw_past i ht _ _ _ _ hx hy,
    (d.block i).hscale t ht _ _ hx,Function.update_self]

theorem innovation_square {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (b : Option (Reading (p (t+1)) ι))
    {a c D : ℝ} {ρ : ℝ → ℝ} {W : A → ℝ → ℝ}
    (ha : 0 < a) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : p (t+1) = (volume.restrict (Set.Ioc a c)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hw : Measurable (Function.uncurry W))
    (ho : ∀ᵐ y ∂q (t+1), OscillationBound a c ρ (fun v => ((W y v-1:ℝ):ℂ)) D)
    (hi : Integrable (fun z => d.weightedTotal i t z ^ 2) (jointLaw p q)) :
    Integrable (fun w => d.innovation i t b W w ^ 2) (recordLaw p q) ∧
    (∫ w, d.innovation i t b W w ^ 2 ∂recordLaw p q) ≤
      D * exp (d.R i) * ∫ z, d.weightedTotal i t z ^ 2 ∂jointLaw p q := by
  obtain ⟨hf,hj,he⟩ := d.section_energy i t hi
  rw [← he,← integral_const_mul]
  refine refresh_square (recordLaw p q) ((p (t+1)).prod (q (t+1))) (pair_refresh p q (t+1))
    (d.innovation_measurable hc i t b hw) (hj.const_mul _) ?_
  filter_upwards [hf] with w h
  simp only [d.innovation_refresh i ht]
  exact change_bound b (q (t+1)) ha hr hn hm
    ((d.raw_joint hc i t).comp measurable_prodMk_left) h (d.raw_support i t w.1 w.2)
    hw ho ((d.block i).V w.1 t)

end FilterChain
end Irregular
