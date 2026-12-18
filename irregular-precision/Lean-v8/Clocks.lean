import FreshScore

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Calendar times just before the earlier blocks and the current block. -/
structure Calendar where
  test : Test
  prev : ℕ → ℕ
  start : ℕ

def observed (N : ℕ → ℕ) (I a : ℝ) (B : ℕ → ℝ) (t : ℕ) : ℝ :=
  I * N t + a * B (N t)

def clockTrace (P : Calendar) (N : ℕ → ℕ) (I a : ℝ) (B S : ℕ → ℝ) : Trace :=
  { F := fun k t => observed N I a B t - observed N I a B (P.prev k)
    f := fun t => observed N I a B t - observed N I a B P.start
    S := S }

/-- The actual dates used in the drift and random information terms. -/
def dates (P : Calendar) : Finset ℕ :=
  (insert P.start P.test.J.times) ∪
  P.test.K.biUnion (fun k => insert (P.prev k) (P.test.W k).times)

/-- Deterministic weight for the discrepancy between two observation clocks.
    The Brownian increment tolerance b is charged once per endpoint. -/
def charge (P : Calendar) (d : ℕ → ℝ) : ℝ :=
  (∑ k ∈ P.test.K, (peak (P.test.W k) d + d (P.prev k))) +
    (peak P.test.J d + d P.start)

def deviation (N M : ℕ → ℕ) (I a b : ℝ) (t : ℕ) : ℝ :=
  I * |(N t : ℝ) - M t| + a * b

theorem observed_error {N M : ℕ → ℕ} {I a b : ℝ} (hi : 0 ≤ I) (ha : 0 ≤ a)
    {B : ℕ → ℝ} {t : ℕ} (h : |B (N t) - B (M t)| ≤ b) :
    |observed N I a B t - observed M I a B t| ≤ deviation N M I a b t := by
  unfold observed deviation
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg ha]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h ha)

theorem clock_near (P : Calendar) (N M : ℕ → ℕ) {I a b D : ℝ}
    (hi : 0 ≤ I) (ha : 0 ≤ a) (B S : ℕ → ℝ)
    (h : ∀ t ∈ dates P, |B (N t) - B (M t)| ≤ b)
    (hc : charge P (deviation N M I a b) ≤ D) :
    Near P.test (clockTrace P N I a B S) (clockTrace P M I a B S) D := by
  let d := deviation N M I a b
  have H (W : Window) (s : ℕ) (hs : s ∈ dates P) (t : ℕ) (ht : t ∈ W.times)
      (ht' : t ∈ dates P) :
      |(observed N I a B t - observed N I a B s) -
        (observed M I a B t - observed M I a B s)| ≤ peak W d + d s := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add
      ((observed_error hi ha (h t ht')).trans (le_peak W d ht)) (observed_error hi ha (h s hs)))
  refine ⟨fun k => peak (P.test.W k) d + d (P.prev k), peak P.test.J d + d P.start, hc, ?_, ?_⟩
  · intro k hk t ht
    simp only [clockTrace, sub_self, abs_zero, add_zero]
    apply H (P.test.W k) (P.prev k) _ t ht
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_insert_of_mem ht⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_insert_self _ _⟩)
  · intro t ht
    simp only [clockTrace, sub_sub_sub_cancel_right]
    exact H _ _ (mem_union_left _ (mem_insert_self _ _)) _ ht
      (mem_union_left _ (mem_insert_of_mem ht))

/-- Every bad date is included in the exceptional set. Off it the comparison
    uses the same shared scale path S for both clocks. -/
def badDates {Ω : Type*} (P : Calendar) (N M : ℕ → ℕ) (B : Ω → ℕ → ℝ) (b : ℝ) :=
  {ω | ∃ t ∈ dates P, b < |B ω (N t) - B ω (M t)|}

theorem measurable_badDates {Ω : Type*} [MeasurableSpace Ω]
    (P : Calendar) (N M : ℕ → ℕ) (B : Ω → ℕ → ℝ) (b : ℝ)
    (hB : ∀ t, Measurable fun ω => B ω t) :
    MeasurableSet (badDates P N M B b) := by
  rw [show badDates P N M B b =
    ⋃ t ∈ dates P, {ω | b < |B ω (N t) - B ω (M t)|} by ext; simp [badDates]]
  exact (dates P).measurableSet_biUnion fun t _ =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hB _).sub (hB _)))

end Irregular
