import LogProducts
open Real Filter MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → ℝ} {a b χ τ : ℝ}


-- Regression controls for exact statement correspondence.
-- Each check tests definitional equality, not the truth of a changed theorem.
example (ha : 0 < a) (hτ : 0 < τ)
    (hm : ∀ i, Measurable (A i)) (hi : iIndepFun A P)
    (hs : ∀ i, ∀ᵐ ω ∂P, A i ω ∈ Set.Icc a b)
    (hχ : ∀ i, ∫ ω, log (A i ω) ∂P = χ)
    (hv : ∀ i, Var[fun ω => log (A i ω); P] = τ^2)
    {w w' : ℝ → ℝ} {c C K c₀ : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hw : ∀ᶠ x in atTop, c₀ * log x ≤ w x ∧ w x ≤ C * log x ∧
      HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
      c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
      (∀ j, |e j| ≤ K/log (log N)) →
      |(P.map (fun ω (j : ℕ) => log (∏ i ∈ Finset.range j, A i ω) - χ * j)).real
        {V | ∀ j : ℕ, N ^ r₁ ≤ (j:ℝ) → (j:ℝ) ≤ N ^ r₂ →
          V j ≤ τ * √((j:ℝ) * (2*log (log j) + log (log (log j)) -
            2*log (w (log (log j))) + 2*log (log 2 / (2*√Real.pi)))) + τ * √(j:ℝ) * e j} /
        exp (-((∫ x in (log (log N) + log r₁)..(log (log N) + log r₂), w x) / log 2)) - 1| < δ := by
  have H := Lacunary.lemma18_scales ha hτ hm hi hs hχ hv hc hK hc₀ hC hw
  -- open lower endpoint
  fail_if_success
    change (
        ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
          c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
          (∀ j, |e j| ≤ K/log (log N)) →
          |(P.map (fun ω (j : ℕ) => log (∏ i ∈ Finset.range j, A i ω) - χ * j)).real
            {V | ∀ j : ℕ, N ^ r₁ < (j:ℝ) → (j:ℝ) ≤ N ^ r₂ →
              V j ≤ τ * √((j:ℝ) * (2*log (log j) + log (log (log j)) -
                2*log (w (log (log j))) + 2*log (log 2 / (2*√Real.pi)))) + τ * √(j:ℝ) * e j} /
            exp (-((∫ x in (log (log N) + log r₁)..(log (log N) + log r₂), w x) / log 2)) - 1| < δ) at H
  -- reversed sign for this perturbation
  fail_if_success
    change (
        ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
          c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
          (∀ j, |e j| ≤ K/log (log N)) →
          |(P.map (fun ω (j : ℕ) => log (∏ i ∈ Finset.range j, A i ω) - χ * j)).real
            {V | ∀ j : ℕ, N ^ r₁ ≤ (j:ℝ) → (j:ℝ) ≤ N ^ r₂ →
              V j ≤ τ * √((j:ℝ) * (2*log (log j) + log (log (log j)) -
                2*log (w (log (log j))) + 2*log (log 2 / (2*√Real.pi)))) - τ * √(j:ℝ) * e j} /
            exp (-((∫ x in (log (log N) + log r₁)..(log (log N) + log r₂), w x) / log 2)) - 1| < δ) at H
  -- wrong barrier constant
  fail_if_success
    change (
        ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
          c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
          (∀ j, |e j| ≤ K/log (log N)) →
          |(P.map (fun ω (j : ℕ) => log (∏ i ∈ Finset.range j, A i ω) - χ * j)).real
            {V | ∀ j : ℕ, N ^ r₁ ≤ (j:ℝ) → (j:ℝ) ≤ N ^ r₂ →
              V j ≤ τ * √((j:ℝ) * (2*log (log j) + log (log (log j)) -
                2*log (w (log (log j))) + 2*log (log 2 / (4*√Real.pi)))) + τ * √(j:ℝ) * e j} /
            exp (-((∫ x in (log (log N) + log r₁)..(log (log N) + log r₂), w x) / log 2)) - 1| < δ) at H
  -- wrong normalization in Q
  fail_if_success
    change (
        ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
          c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
          (∀ j, |e j| ≤ K/log (log N)) →
          |(P.map (fun ω (j : ℕ) => log (∏ i ∈ Finset.range j, A i ω) - χ * j)).real
            {V | ∀ j : ℕ, N ^ r₁ ≤ (j:ℝ) → (j:ℝ) ≤ N ^ r₂ →
              V j ≤ τ * √((j:ℝ) * (2*log (log j) + log (log (log j)) -
                2*log (w (log (log j))) + 2*log (log 2 / (2*√Real.pi)))) + τ * √(j:ℝ) * e j} /
            exp (-((∫ x in (log (log N) + log r₁)..(log (log N) + log r₂), w x) / log 3)) - 1| < δ) at H
  exact H
