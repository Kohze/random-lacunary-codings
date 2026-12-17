import CycleError

open Filter Real Finset
noncomputable section
namespace Lacunary

/-- Relative survival asymptotic for two distinct arrays of cycle bounds.
Both arrays and the hazards may change with the horizon. -/
theorem relative_survival_limit
    (s t : ℕ → Finset ℕ) (p q : ℕ → ℕ → ℝ) (Q E ε P : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, ∀ i ∈ s n, 0 ≤ p n i ∧ p n i ≤ 1/2)
    (hq : ∀ᶠ n in atTop, ∀ i ∈ t n, 0 ≤ q n i ∧ q n i ≤ 1/2)
    (h₁ : ∀ᶠ n in atTop, |(∑ i ∈ s n, p n i) - Q n| ≤ E n)
    (h₂ : ∀ᶠ n in atTop, |(∑ i ∈ t n, q n i) - Q n| ≤ E n)
    (hl : ∀ᶠ n in atTop, (∏ i ∈ s n, (1 - p n i)) - ε n ≤ P n)
    (hu : ∀ᶠ n in atTop, P n ≤ (∏ i ∈ t n, (1 - q n i)) + ε n)
    (hE : Tendsto E atTop (nhds 0))
    (hSq : Tendsto (fun n => ∑ i ∈ s n, (p n i)^2) atTop (nhds 0))
    (hε : Tendsto (fun n => ε n * exp (Q n)) atTop (nhds 0)) :
    Tendsto (fun n => P n * exp (Q n)) atTop (nhds 1) := by
  have hh : ∀ᶠ n in atTop,
      exp (-E n - 2 * ∑ i ∈ s n, (p n i)^2) - ε n * exp (Q n) ≤ P n * exp (Q n) ∧
      P n * exp (Q n) ≤ exp (E n) + ε n * exp (Q n) := by
    filter_upwards [hp,hq,h₁,h₂,hl,hu] with n a b c d e f
    exact avoidance_relative_error _ _ _ _ _ _ _ _ a b c d e f
  have lo := (hE.neg.sub (hSq.const_mul 2)).rexp.sub hε
  have up := hE.rexp.add hε
  simp only [neg_zero, mul_zero, sub_zero, exp_zero, add_zero] at lo up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    (hh.mono (fun _ h => h.1)) (hh.mono (fun _ h => h.2))

/-- Uniformity over a varying family follows by testing arbitrary
sequences of admissible choices. Empty initial families may be padded. -/
theorem uniform_survival_bounds {ι : ℕ → Type*} [∀ n, Nonempty (ι n)]
    (P Q : ∀ n : ℕ, ι n → ℝ)
    (h : ∀ u : (n : ℕ) → ι n,
      Tendsto (fun n => P n (u n) * exp (Q n (u n))) atTop (nhds 1)) :
    ∀ᶠ n in atTop, ∀ i : ι n,
      (1/2 : ℝ) ≤ P n i * exp (Q n i) ∧ P n i * exp (Q n i) ≤ 2 := by
  classical
  let G (n : ℕ) (i : ι n) := (1/2 : ℝ) ≤ P n i * exp (Q n i) ∧ P n i * exp (Q n i) ≤ 2
  have choice (n : ℕ) : ∃ i : ι n, G n i → ∀ j, G n j := by
    by_cases h' : ∀ j, G n j
    · exact ⟨Classical.arbitrary _,fun _ => h'⟩
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    exact ⟨i,fun hg => (hi hg).elim⟩
  choose u hu using choice
  filter_upwards [(h u).eventually (Icc_mem_nhds (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (1:ℝ) < 2))] with n hn
  exact hu n hn

end Lacunary
