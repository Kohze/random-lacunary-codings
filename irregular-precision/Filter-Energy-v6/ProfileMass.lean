import RawIntegral
import ReadingUnit

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
namespace FilterChain

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

private theorem profile_int (r : ℕ → ℤ) (i : ℕ) (x : Scales) (y : Letters A) :
    Integrable ((d.profile r i).f x y) := by
  let F := d.profile r i
  have hm : Measurable (F.f x y) := (F.slice y).comp measurable_prodMk_left
  let I := Set.Icc (-d.R i) (d.R i)
  have hi : Integrable (I.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  refine ((F.square x y).add hi).mono' hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (F.nonneg x y u),Pi.add_apply]
  by_cases hu : u ∈ I
  · rw [Set.indicator_of_mem hu]
    nlinarith [sq_nonneg (F.f x y u - 1)]
  simp [F.support x y u hu,Set.indicator_of_notMem hu]

private theorem terminal_step (r : ℕ → ℤ) (i : ℕ) (x : Scales) (y : Letters A)
    {M : ℝ} (h : (∫ u, (d.profile r i).f x y u) ≤ M) :
    let F := classOutput ((d.profile r i).f x y) ((d.block i).L x) (d.s i) (d.n i)
      ((d.block i).V x) (historyCharge r i)
      (finalClass ((d.block i).L x) (d.block i).hsn ((d.block i).V x) (d.block i).G (r i)) y
    Measurable F ∧ (∀ u, 0 ≤ F u) ∧ Integrable F ∧
      (∫ u, F u) ≤ M * (d.block i).D₀ ^ (Icc (d.s i) (d.n i)).card := by
  intro F
  let P := (d.block i).path (d.profile r i) (historyCharge r i) (r i) x y y 0
  let J := Icc (d.s i) (d.n i)
  have hd : 0 ≤ P.D :=
    let h₀ := P.hn 0 (d.s i) (mem_Icc.mpr ⟨le_rfl,(d.block i).hsn⟩) (y (d.s i))
    h₀.1.trans h₀.2
  have hm : Measurable F :=
    ((cut_measurable P.hfm P.hl (d.s i) (d.n i) (budgetCap P.V P.B)).indicator P.hme).comp
      measurable_prodMk_right
  have hb (u : ℝ) : 0 ≤ F u ∧ F u ≤ P.f u * P.D ^ J.card := by
    have hz := mul_nonneg (P.hf u) (pow_nonneg hd J.card)
    change 0 ≤ classOutput P.f P.L (d.s i) (d.n i) P.V P.B P.E y u ∧
      classOutput P.f P.L (d.s i) (d.n i) P.V P.B P.E y u ≤ _
    unfold classOutput cutDensity
    by_cases he : (u,y) ∈ P.E
    · rw [Set.indicator_of_mem he]
      by_cases hu : (u,y) ∈ survived P.L (d.s i) (d.n i) (budgetCap P.V P.B)
      · rw [Set.indicator_of_mem hu]
        unfold through testLikelihood
        have hl := fun j hj => P.hn u j hj (y j)
        refine ⟨mul_nonneg (P.hf _) (prod_nonneg fun j hj => (hl j hj).1),
          mul_le_mul_of_nonneg_left ?_ (P.hf u)⟩
        rw [← prod_const]
        exact prod_le_prod₀ (fun j hj => (hl j hj).1) (fun j hj => (hl j hj).2)
      rw [Set.indicator_of_notMem hu]
      exact ⟨le_rfl,hz⟩
    rw [Set.indicator_of_notMem he]
    exact ⟨le_rfl,hz⟩
  have ht := (d.profile_int r i x y).mul_const (P.D ^ J.card)
  have hi : Integrable F := by
    refine ht.mono' hm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (hb u).1]
    exact (hb u).2
  refine ⟨hm,fun u => (hb u).1,hi,(integral_mono hi ht (fun u => (hb u).2)).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hd J.card)

/-- A pathwise mass envelope for each incoming history. Subprobability
    reset kernels suffice, even on records of probability zero. -/
theorem profile_mass (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) (x : Scales) (y : Letters A) :
    Integrable ((d.profile r i).f x y) ∧
      (∫ u, (d.profile r i).f x y u) ≤
        ∏ j ∈ range i, (d.block j).D₀ ^ (Icc (d.s j) (d.n j)).card := by
  refine ⟨d.profile_int r i x y,?_⟩
  induction i with
  | zero => simpa only [profile,range_zero,prod_empty] using hm x y
  | succ i ih =>
    let F := classOutput ((d.profile r i).f x y) ((d.block i).L x) (d.s i) (d.n i)
      ((d.block i).V x) (historyCharge r i)
      (finalClass ((d.block i).L x) (d.block i).hsn ((d.block i).V x) (d.block i).G (r i)) y
    obtain ⟨hf,hp,hi,he⟩ := d.terminal_step r i x y ih
    have hk : Measurable ((d.block i).K x) := (d.block i).hkm.comp measurable_prodMk_left
    have hsp : (∫ z, spread ((d.block i).K x) F z) =
        (∫ u, F u) * ∫ v, (d.block i).K x v := by
      simpa only [mul_one,integral_const_mul] using
        spread_test hk ((d.block i).hk x) hf hi (H:=fun _ => 1) measurable_const (B:=1) (by simp)
    rw [prod_range_succ]
    change (∫ z, spread ((d.block i).K x) F z) ≤ _
    rw [hsp]
    exact (mul_le_of_le_one_right (integral_nonneg hp) ((d.block i).hk₁ x)).trans he

/-- The selected output just before the next reset convolution. -/
theorem terminal_mass (hm : ∀ x y, (∫ u, d.initial.f x y u) ≤ 1)
    (r : ℕ → ℤ) (i : ℕ) (x : Scales) (y : Letters A) :
    let F := classOutput ((d.profile r i).f x y) ((d.block i).L x) (d.s i) (d.n i)
      ((d.block i).V x) (historyCharge r i)
      (finalClass ((d.block i).L x) (d.block i).hsn ((d.block i).V x) (d.block i).G (r i)) y
    Integrable F ∧ (∫ u, F u) ≤
      (∏ j ∈ range i, (d.block j).D₀ ^ (Icc (d.s j) (d.n j)).card) *
      (d.block i).D₀ ^ (Icc (d.s i) (d.n i)).card :=
  (d.terminal_step r i x y (d.profile_mass hm r i x y).2).2.2

end FilterChain
end Irregular
