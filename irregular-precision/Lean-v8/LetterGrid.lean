import GridSeparation
import ProductLikelihood
import TrimTransfer

open Filter MeasureTheory Finset Real
noncomputable section
namespace Irregular

variable {κ A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {Ω : Type*} [MeasurableSpace Ω]

/-- The one-letter fields are deterministic given the side information.
    Normalization is imposed only on selected coordinates of genuine paths. -/
structure LetterGrid (G : EpochGrid κ) (p : ℕ → Measure A) where
  dates : ℕ → Candidate κ → Finset ℕ
  factor : ℕ → Candidate κ → ℕ → A → ℝ
  nn : ∀ n, ∀ j ∈ candidates G n, ∀ t ∈ dates n j, ∀ y, 0 ≤ factor n j t y
  intg : ∀ n, ∀ j ∈ candidates G n, ∀ t ∈ dates n j, Integrable (factor n j t) (p t)
  mean : ∀ n, ∀ j ∈ candidates G n, ∀ t ∈ dates n j, (∫ y, factor n j t y ∂p t) ≤ 1

variable {G : EpochGrid κ} {p : ℕ → Measure A} [∀ i, IsProbabilityMeasure (p i)]
  (R : LetterGrid G p)

def wins (n : ℕ) (x : ℕ → A) :=
  ∃ j ∈ candidates G n, (∀ t ∈ R.dates n j, 0 < R.factor n j t (x t)) ∧
    testPenalty G n j ≤ ∑ t ∈ R.dates n j, log (R.factor n j t (x t))

theorem letter_grid_separation (μ : Measure Ω) (Y : Ω → ℕ → A) (hy : Measurable Y)
    (m : ℕ) (hd : ∀ᶠ n in atTop, ∀ j ∈ candidates G n, ∀ t ∈ R.dates n j, m ≤ t)
    (hw : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, wins R n (Y ω)) :
    (Measure.infinitePi p).map (dropLetters m) ⟂ₘ (μ.map Y).map (dropLetters m) := by
  let L := fun n j => testLikelihood (R.dates n j) (R.factor n j)
  have h (n : ℕ) (j : Candidate κ) (hj : j ∈ candidates G n) :=
    test_likelihood p (R.dates n j) (R.factor n j)
      (R.nn n j hj) (R.intg n j hj) (R.mean n j hj)
  refine grid_separation G _ _ (dropLetters m) (Measurable.of_eval fun i => measurable_pi_apply (m+i)) L
    ?_ (fun n j hj => ae_of_all _ (h n j hj).1)
    (fun n j hj => (h n j hj).2.1) (fun n j hj => (h n j hj).2.2) ?_
  · filter_upwards [hd] with n hn j hj
    exact test_suffix m _ _ (hn j hj)
  let E := likelihoodHit (candidates G) L (testPenalty G)
  have hm : ∀ n, MeasurableSet (E n) := by
    intro n
    apply (candidates G n).measurableSet_biUnion
    intro j _
    apply measurableSet_le measurable_const
    exact Finset.measurable_prod _ fun t _ =>
      (measurable_of_countable (R.factor n j t)).comp (measurable_pi_apply t)
  have ha : ∀ᵐ x ∂μ.map Y, x ∈ limsup E atTop := by
    rw [ae_iff]
    change μ.map Y (limsup E atTop)ᶜ = 0
    rw [Measure.map_apply hy (MeasurableSet.measurableSet_limsup hm).compl]
    change μ {ω | Y ω ∉ limsup E atTop} = 0
    rw [← ae_iff]
    filter_upwards [hw] with ω hω
    apply mem_limsup_iff_frequently_mem.mpr
    apply hω.mono
    rintro n ⟨j,hj,hp,ht⟩
    exact Set.mem_iUnion₂.mpr ⟨j,hj,log_test _ _ _ hp ht⟩
  filter_upwards [ha] with x hx
  apply (mem_limsup_iff_frequently_mem.mp hx).mono
  intro n hh
  obtain ⟨j,hj,hh'⟩ := Set.mem_iUnion₂.mp hh
  exact ⟨j,hj,hh'⟩

/-- Conditional on covering the trimmed segments by the deterministic
    candidate family, the positive margin separates the two suffix laws. -/
theorem ticket_separation (μ : Measure Ω) (Y : Ω → ℕ → A) (hy : Measurable Y)
    (q : Resets) (O : Set ℕ) (F S V : Ω → ℕ → ℝ) (m a : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ᶠ n in atTop, ∀ j ∈ candidates G n, ∀ t ∈ R.dates n j, m ≤ t)
    (hf : ∀ᵐ ω ∂μ, ∀ i t : ℕ, i ≤ t → F ω t-F ω i ≤
      M*((observationCount O t:ℝ)-observationCount O i))
    (hv : ∀ᵐ ω ∂μ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t, V ω t ≤ S ω t+D)
    (hs : ∀ᵐ ω ∂μ, ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
      (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2*resetBuffer q u))
    (hcover : ∀ᵐ ω ∂μ, ∀ᶠ u : Eligible q in cofinite,
      trimmedTicket q O (F ω) (V ω) (q.s a) u → wins R u.val.1 (Y ω)) :
    (Measure.infinitePi p).map (dropLetters m) ⟂ₘ (μ.map Y).map (dropLetters m) := by
  refine letter_grid_separation R μ Y hy m hd ?_
  filter_upwards [hf,hv,hs,hcover] with ω h₁ h₂ h₃ h₄
  obtain ⟨D,hD,hv'⟩ := h₂
  have h := trimmed_frequent q O _ _ _ hM hD h₁ hv' h₃ a
  exact fun hh => h ((h₄.and ((eligible_epoch_tendsto q).eventually hh)).mono
    fun _ h' ht => h'.2 (h'.1 ht))

end Irregular
