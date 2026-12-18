import KeptBlocks
import MaskedSeries
open Real Filter Finset
noncomputable section
namespace Irregular

theorem kept_window (q : Resets) {k : ℕ} (h : longAt (sparseResets q) k) :
    blockWindow (sparseResets q) k = blockWindow q (keepIndex q k) := by
  have he := kept_last q (consecutive_of_long q h)
  unfold blockWindow
  simp only [he]
  rfl

theorem kept_times (q : Resets) (l : ℕ) {k : ℕ} (h : longAt (sparseResets q) k) :
    eligibleTimes (sparseResets q) (l,k) = eligibleTimes q (l,keepIndex q k) := by
  simp only [eligibleTimes,kept_window q h]
  rfl

def liftEligible (q : Resets) (u : Eligible (sparseResets q)) : Eligible q :=
  ⟨(u.val.1,keepIndex q u.val.2), by
    rw [← kept_times q _ (eligible_long _ u)]
    exact u.property⟩

theorem lift_bijective (q : Resets) : Function.Bijective (liftEligible q) := by
  constructor
  · intro u v huv
    have h := congrArg Subtype.val huv
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext hx ((keep_strict q).injective hy))
  intro u
  obtain ⟨k,hk,_⟩ := original_long_kept q (i:=u.val.2) (eligible_long q u)
  have hl : longAt q (keepIndex q k) := hk.symm ▸ (show longAt q u.val.2 from eligible_long q u)
  have he := kept_times q u.val.1 ((kept_long_iff q k).mpr hl)
  rw [hk] at he
  exact ⟨⟨(u.val.1,k),by rw [he]; exact u.property⟩,Subtype.ext (Prod.ext rfl hk)⟩

def thinEquiv (q : Resets) : Eligible (sparseResets q) ≃ Eligible q :=
  Equiv.ofBijective _ (lift_bijective q)

theorem kept_score (q : Resets) (u : Eligible (sparseResets q)) (N : ℕ → ℕ)
    (I a τ : ℝ) (D x : ℕ → ℝ) :
    value (exactCalendar (sparseResets q) u).test
      (walkTrace (exactCalendar (sparseResets q) u) N I a τ D x) =
    value (exactCalendar q (liftEligible q u)).test
      (walkTrace (exactCalendar q (liftEligible q u)) N I a τ D x) := by
  have ht : (exactCalendar (sparseResets q) u).test.J =
      (exactCalendar q (liftEligible q u)).test.J := by
    have he : eligibleTimes (sparseResets q) u.val = eligibleTimes q (liftEligible q u).val :=
      kept_times q _ (eligible_long _ u)
    simp only [exactCalendar,he]
  unfold value score
  apply congrArg₂ (· + ·)
  · have hh : (exactCalendar q (liftEligible q u)).test.K =
        ((exactCalendar (sparseResets q) u).test.K).image (keepIndex q) := (long_image q _).symm
    rw [hh,sum_image (keep_strict q).injective.injOn]
    refine sum_congr rfl ?_
    intro k hk
    have hl : longAt (sparseResets q) k := (mem_filter.mp hk).2
    simp only [exactCalendar,kept_window q hl,kept_last q (consecutive_of_long q hl)]
    rfl
  rw [ht]
  rfl

theorem kept_mass (q : Resets) (O : Set ℕ) (I v χ τ : ℝ) (u : Eligible (sparseResets q)) :
    maskedMass (sparseResets q) O I v χ τ u = maskedMass q O I v χ τ (thinEquiv q u) := by
  change _ = maskedMass q O I v χ τ (liftEligible q u)
  simp only [maskedMass,canonicalHitProb,kept_score]

theorem thinning_iff (q : Resets) (O : Set ℕ) (I v χ τ : ℝ) :
    Summable (maskedMass (sparseResets q) O I v χ τ) ↔ Summable (maskedMass q O I v χ τ) := by
  have he : maskedMass (sparseResets q) O I v χ τ =
      maskedMass q O I v χ τ ∘ thinEquiv q := funext (kept_mass q O I v χ τ)
  rw [he]
  exact (thinEquiv q).summable_iff

end Irregular
