import LogProducts
section
open Lean Elab Command

private partial def collectLocal (env : Environment) (n : Name)
    (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  if !(`Lacunary).isPrefixOf n && !n.toString.contains "Lacunary." then return seen
  let mut out := seen.insert n
  let some ci := env.find? n | return out
  let some body := ci.value? true | return out
  for child in body.getUsedConstants do
    out := collectLocal env child out
  return out

run_cmd do
  let env ← getEnv
  for root in [``Lacunary.lemma18_scales] do
    for n in (collectLocal env root {}).toList do
      if let some (.thmInfo _) := env.find? n then
        logInfo m!"EDGE {root} {n}"


end
open Real Filter MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → ℝ} {a b χ τ : ℝ}

/-- Independent statement check with all project definitions expanded. -/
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
        exp (-((∫ x in (log (log N) + log r₁)..(log (log N) + log r₂), w x) / log 2)) - 1| < δ :=
  Lacunary.lemma18_scales ha hτ hm hi hs hχ hv hc hK hc₀ hC hw
