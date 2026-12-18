import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Nat

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem square_domination {μ : Measure Ω} {X Y : Ω → ℝ} (hy : Measurable Y)
    (he : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ X ω)
    (hi : Integrable (fun ω => X ω ^ 2) μ) :
    Integrable (fun ω => Y ω ^ 2) μ ∧
      (∫ ω, Y ω ^ 2 ∂μ) ≤ ∫ ω, X ω ^ 2 ∂μ := by
  have hd : (fun ω => Y ω ^ 2) ≤ᵐ[μ] (fun ω => X ω ^ 2) :=
    he.mono fun _ h => pow_le_pow_left₀ h.1 h.2 2
  have hj : Integrable (fun ω => Y ω ^ 2) μ := by
    refine hi.mono' (hy.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hd] with ω h
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Y ω))]
  exact ⟨hj,integral_mono_ae hj hi hd⟩

/-- A truncated update with a nonpositive incoming cross term incurs at
    most the square integral of its innovation. Iteration costs one such
    term per step, even when the common measure is infinite. -/
theorem linear_block (μ : Measure Ω) {U Z : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {s n : ℕ} (hsn : s ≤ n) {C J : ℝ}
    (hu : ∀ j, Measurable (U j)) (hz : ∀ j, Measurable (Z j)) (hy : Measurable Y)
    (ha : Integrable (fun ω => U s ω ^ 2) μ) (ha' : (∫ ω, U s ω ^ 2 ∂μ) ≤ C)
    (hi : ∀ j ∈ Ico s n, Integrable (fun ω => Z j ω ^ 2) μ)
    (hi' : ∀ j ∈ Ico s n, (∫ ω, Z j ω ^ 2 ∂μ) ≤ J)
    (hd : ∀ j ∈ Ico s n, ∀ᵐ ω ∂μ, 0 ≤ U (j+1) ω ∧ U (j+1) ω ≤ U j ω + Z j ω)
    (he : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ U n ω)
    (hc : ∀ j ∈ Ico s n, Integrable (fun ω => U j ω * Z j ω) μ →
      (∫ ω, U j ω * Z j ω ∂μ) ≤ 0) :
    Integrable (fun ω => Y ω ^ 2) μ ∧ (∫ ω, Y ω ^ 2 ∂μ) ≤ C + ((n-s:ℕ):ℝ)*J := by
  have hsteps : ∀ j : ℕ, s ≤ j → j ≤ n →
      Integrable (fun ω => U j ω ^ 2) μ ∧
      (∫ ω, U j ω ^ 2 ∂μ) ≤ C + ((j-s:ℕ):ℝ)*J := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨ha,by simpa using ha'⟩
    | succ j hj ih =>
      intro h
      have hj' : j ∈ Ico s n := mem_Ico.mpr ⟨hj,h⟩
      obtain ⟨hiu,hbu⟩ := ih (Nat.le_of_succ_le h)
      have hiz := hi j hj'
      have h₂u := (memLp_two_iff_integrable_sq (hu j).aestronglyMeasurable).mpr hiu
      have h₂z := (memLp_two_iff_integrable_sq (hz j).aestronglyMeasurable).mpr hiz
      have hcross : Integrable (fun ω => U j ω * Z j ω) μ := h₂u.integrable_mul h₂z
      have hp := hc j hj' hcross
      let X := fun ω => U j ω + Z j ω
      have hsplit : (fun ω => X ω ^ 2) =
          fun ω => U j ω ^ 2 + 2 * (U j ω * Z j ω) + Z j ω ^ 2 := by
        funext ω
        unfold X
        ring
      have hsum : Integrable (fun ω => X ω ^ 2) μ := by
        rw [hsplit]
        exact (hiu.add (hcross.const_mul 2)).add hiz
      obtain ⟨hint,hb⟩ := square_domination (X:=X) (hu (j+1)) (hd j hj') hsum
      refine ⟨hint,hb.trans ?_⟩
      have hs : Integrable (fun ω => U j ω ^ 2 + 2 * (U j ω * Z j ω)) μ :=
        hiu.add (hcross.const_mul 2)
      rw [hsplit,integral_add hs hiz,
        integral_add hiu (hcross.const_mul 2),integral_const_mul,
        show j+1-s = j-s+1 by omega,Nat.cast_add_one]
      linarith only [hbu,hp,hi' j hj']
  obtain ⟨hiu,hbu⟩ := hsteps n hsn le_rfl
  obtain ⟨hiy,hby⟩ := square_domination hy he hiu
  exact ⟨hiy,hby.trans hbu⟩

/-- Sharpness under a probability law, simultaneously at all horizons.
    On the surviving interval the next multiplier is (k+2)/(k+1)
    with probability (k+1)/(k+2), and vanishes otherwise. -/
theorem linear_block_sharp :
    ∃ (μ : Measure ℝ) (U Z : ℕ → ℝ → ℝ), IsProbabilityMeasure μ ∧
      ∀ k : ℕ, Measurable (U k) ∧ Measurable (Z k) ∧
        (∀ x, 0 ≤ U k x ∧ U (k+1) x = U k x + Z k x) ∧
        Integrable (fun x => U k x ^ 2) μ ∧ Integrable (fun x => Z k x ^ 2) μ ∧
        Integrable (fun x => U k x * Z k x) μ ∧
        (∫ x, U k x ∂μ) = 1 ∧ (∫ x, U k x ^ 2 ∂μ) = (k:ℝ)+1 ∧
        (∫ x, U k x * Z k x ∂μ) = 0 ∧ (∫ x, Z k x ^ 2 ∂μ) = 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let a (k : ℕ) := (k:ℝ)+1
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  let S (k : ℕ) := Set.Ioc (0:ℝ) (a k)⁻¹
  have hm (k : ℕ) : MeasurableSet (S k) := measurableSet_Ioc
  have hs : Antitone S := by
    intro i j hij
    refine Set.Ioc_subset_Ioc le_rfl ?_
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (ha i) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  let U (k : ℕ) := (S k).indicator (fun _ => a k)
  let Z (k : ℕ) (x : ℝ) := U (k+1) x - U k x
  have hu (k : ℕ) : Measurable (U k) := measurable_const.indicator (hm k)
  have hi (k : ℕ) : Integrable (U k) μ := (integrable_const _).indicator (hm k)
  have hu₁ (k : ℕ) : (∫ x, U k x ∂μ) = 1 := by
    have hsub : S k ⊆ Set.Ioc (0:ℝ) 1 := by simpa [S,a] using hs (Nat.zero_le k)
    unfold U μ
    rw [integral_indicator (hm k),Measure.restrict_restrict_of_subset hsub,
      setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (inv_nonneg.mpr (ha k).le),
      sub_zero,inv_mul_cancel₀ (ha k).ne']
  have he (i j : ℕ) (h : i ≤ j) :
      (fun x => U i x * U j x) = fun x => a i * U j x := by
    funext x
    by_cases hx : x ∈ S j
    · rw [show U i x = a i from Set.indicator_of_mem (hs h hx) _]
    rw [show U j x = 0 from Set.indicator_of_notMem hx _,mul_zero,mul_zero]
  have hsq (k : ℕ) : (fun x => U k x ^ 2) = fun x => a k * U k x := by
    simp only [sq]
    exact he k k le_rfl
  have hu₂ (k : ℕ) : Integrable (fun x => U k x ^ 2) μ ∧
      (∫ x, U k x ^ 2 ∂μ) = a k := by
    rw [hsq,integral_const_mul,hu₁,mul_one]
    exact ⟨(hi k).const_mul _,rfl⟩
  refine ⟨μ,U,Z,hμ,?_⟩
  intro k
  have hcr : (fun x => U k x * Z k x) =
      fun x => a k * U (k+1) x - U k x ^ 2 := by
    funext x
    unfold Z
    rw [mul_sub,congrFun (he k (k+1) (Nat.le_succ k)) x,sq]
  have hi₁ : Integrable (fun x => U k x * Z k x) μ := by
    rw [hcr]
    exact ((hi (k+1)).const_mul _).sub (hu₂ k).1
  have hc : (∫ x, U k x * Z k x ∂μ) = 0 := by
    rw [hcr,integral_sub ((hi (k+1)).const_mul _) (hu₂ k).1,integral_const_mul,
      hu₁,(hu₂ k).2,mul_one,sub_self]
  have hn (x : ℝ) : 0 ≤ U k x ∧ U (k+1) x = U k x + Z k x := by
    refine ⟨?_,by unfold Z; ring⟩
    exact Set.indicator_nonneg (fun _ _ => (ha k).le) _
  have hz : (fun x => Z k x ^ 2) =
      fun x => U (k+1) x ^ 2 - (U k x ^ 2 + 2*(U k x * Z k x)) := by
    funext x
    rw [(hn x).2]
    ring
  have hj : Integrable (fun x => U k x ^ 2 + 2*(U k x * Z k x)) μ :=
    (hu₂ k).1.add (hi₁.const_mul 2)
  refine ⟨hu k,(hu (k+1)).sub (hu k),hn,(hu₂ k).1,?_,hi₁,hu₁ k,(hu₂ k).2,hc,?_⟩
  · rw [hz]
    exact (hu₂ (k+1)).1.sub hj
  rw [hz,integral_sub (hu₂ (k+1)).1 hj,integral_add (hu₂ k).1 (hi₁.const_mul _),
    (hu₂ (k+1)).2,(hu₂ k).2,integral_const_mul,hc]
  unfold a
  push_cast
  ring

end Irregular
