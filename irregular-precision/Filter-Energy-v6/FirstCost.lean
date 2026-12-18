import ChainTail
import BoundResponse
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


open FilterChain
variable {ι : Type*} {t : ℕ}

theorem first_cost (T : Test p q ι t) {B R : ℝ} (hb : 0 ≤ B)
    (hw : ∀ y v, |T.W y v - 1| ≤ B)
    {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ u, 0 ≤ f u)
    (hi : Integrable f) (hm : (∫ u, f u) ≤ 1)
    (hj : Integrable (fun u => f u^2))
    (hz : ∀ u, u ∉ Set.Icc (-R) R → f u = 0) (s L : ℝ) :
    let ν := (p (t+1)).prod (q (t+1))
    let Z := fun z : ℝ × A => massChange T.b f T.W s z.1 z.2
    (∫ z, |Z z| ∂ν) ≤
      exp (-L/2) * (1 + T.D * exp R * ∫ u, f u^2) + (if s < L then B else 0) := by
  intro ν Z
  have hmz : Measurable Z := change_measurable T.b (F:=fun _ : ℝ × A => f)
    (hf.comp measurable_snd) T.hw measurable_const measurable_fst measurable_snd
  have hbz (z : ℝ × A) : |Z z| ≤ B :=
    read_bound _ hb (scalar_response_bound hb hn hi hm (hw z.2) s) _
  have hiz : Integrable Z ν := (integrable_const B).mono' hmz.aestronglyMeasurable
    (ae_of_all _ hbz)
  have hd := T.hd
  have hE : 0 ≤ ∫ u, f u ^ 2 := integral_nonneg fun _ => sq_nonneg _
  split_ifs with h
  · have hle := integral_mono hiz.abs (integrable_const B) hbz
    rw [integral_const,probReal_univ,one_smul] at hle
    exact hle.trans (le_add_of_nonneg_left (by positivity))
  rw [add_zero]
  obtain ⟨hi₂,he⟩ := change_bound T.b (q (t+1)) T.ha T.hr T.hn T.hm hf hj hz T.hw T.ho s
  change (∫ z, Z z^2 ∂ν) ≤ _ at he
  simp_rw [mul_pow] at he
  rw [integral_const_mul] at he
  have he' : (∫ z, Z z^2 ∂ν) ≤ exp (-L/2)^2 * (T.D * exp R * ∫ u, f u^2) := by
    refine he.trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by linarith)) 2
  let e := exp (-L/2)
  have het : 0 < e := exp_pos _
  have hz' (z : ℝ × A) : e * |Z z| ≤ e^2 + Z z^2 := by
    nlinarith only [sq_nonneg (e - |Z z|),sq_abs (Z z),sq_nonneg e,sq_nonneg (Z z)]
  have hle := integral_mono (hiz.abs.const_mul e) ((integrable_const (e^2)).add hi₂) hz'
  rw [integral_const_mul,integral_add' (integrable_const _) hi₂,integral_const,
    probReal_univ,one_smul] at hle
  apply le_of_mul_le_mul_left _ het
  exact hle.trans ((add_le_add_right he' _).trans_eq (by unfold e; ring))

end Irregular
