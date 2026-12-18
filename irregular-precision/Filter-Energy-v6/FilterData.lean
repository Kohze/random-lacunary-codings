import StreamBlock
import BlockApplication
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

abbrev Scales := ℕ → ℝ
abbrev Letters (A : Type*) := ℕ → A

/-- The incoming unnormalised density may use the current reset report
    and only the letters strictly before the current block. -/
structure Incoming (A : Type*) [MeasurableSpace A] (s : ℕ) (R : ℝ) where
  f : Scales → Letters A → ℝ → ℝ
  nonneg : ∀ x y u, 0 ≤ f x y u
  joint : Measurable fun z : (Scales × ℝ) × Letters A => f z.1.1 z.2 z.1.2
  square : ∀ x y, Integrable (fun u => f x y u ^ 2)
  support : ∀ x y u, u ∉ Set.Icc (-R) R → f x y u = 0
  past : ∀ y, UsesThrough s (fun x => f x y)
  prior : ∀ x y y', (∀ i, i < s → y i = y' i) → f x y = f x y'

variable {A κ : Type*} [MeasurableSpace A] {s n : ℕ} {R C : ℝ}

def jointLaw (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] :=
  ((Measure.infinitePi p).prod (volume : Measure ℝ)).prod (Measure.infinitePi q)

def Incoming.value (F : Incoming A s R) (w : (Scales × ℝ) × Letters A) :=
  F.f w.1.1 w.2 w.1.2

def Incoming.finite (F : Incoming A s R) (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] :=
  Integrable (fun w => F.value w ^ 2) (jointLaw p q)

def Incoming.energy (F : Incoming A s R) (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] :=
  ∫ w, F.value w ^ 2 ∂jointLaw p q

theorem Incoming.slice (F : Incoming A s R) (y : Letters A) :
    Measurable fun z : Scales × ℝ => F.f z.1 y z.2 :=
  F.joint.comp measurable_prodMk_right

/-- Local data reused for all incoming densities and all class histories.
    The multiplier and letter laws are fixed across consecutive blocks. -/
structure FilterBlock (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (κ : Type*) (s n : ℕ) (R C : ℝ) where
  hsn : s ≤ n
  L : Scales → ℝ → ℕ → A → ℝ
  V : Scales → ℕ → ℝ
  G : ℝ
  D₀ : ℝ
  M : ℝ
  hM₀ : 0 ≤ M
  K : Scales → ℝ → ℝ
  hk : ∀ x, Integrable (K x)
  hk₁ : ∀ x, (∫ u, K x u) ≤ 1
  hk₂ : ∀ x, Integrable (fun u => K x u ^ 2)
  hkm : Measurable (Function.uncurry K)
  hkn : ∀ x u, 0 ≤ K x u
  hks : ∀ x u, u ∉ Set.Icc (-C) C → K x u = 0
  S : Finset A
  hs : ∀ t ∈ Ico s n, ∀ᵐ y ∂q (t+1), y ∈ S
  T : Finset κ
  D : κ → Set ℝ
  g : ℝ → κ
  hg : ∀ᵐ y ∂p (n+1), g y ∈ T
  ht : ∀ i ∈ T, MeasurableSet {x | g x = i}
  a : ℝ
  b : ℝ
  ρ : ℕ → ℝ → ℝ
  ψ : ℝ → ℝ
  hd : ∀ i ∈ T, (p (n+1)).real {x | g x = i} = ∫ y in D i, ψ y
  hK : ∀ x, K x = logBin ψ D (g (x (n+1)))
  hr : ∀ t ∈ Ico s n, Measurable (ρ t)
  hrn : ∀ t ∈ Ico s n, ∀ x, 0 ≤ ρ t x
  hrp : ∀ t ∈ Ico s n, p (t+1) =
    (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ t x))
  W : ℕ → A → ℝ → ℝ
  U : ℕ → A → ℝ
  hw : ∀ x, ∀ t ∈ Ico s n, ∀ u y,
    L x u (t+1) y = W t y (exp (V x t + u) * x (t+1))
  hc : ∀ t ∈ Ico s n, ∀ y ∈ S,
    FreshBound a b (ρ t) ψ T D (fun v => ((W t y v - 1:ℝ):ℂ)) R G (U t y)
  hM : ∀ t ∈ Ico s n, (∑ y ∈ S, (q (t+1)).real {y} * U t y) ≤ M
  hv : ∀ j, Measurable fun ω => V ω j
  hl : ∀ j, Measurable fun z : (Scales × ℝ) × A => L z.1.1 z.1.2 j z.2
  hn : ∀ x u, ∀ j ∈ Icc s n, ∀ y, 0 ≤ L x u j y ∧ L x u j y ≤ D₀
  hi : ∀ x u, ∀ j ∈ Icc s n, Integrable (L x u j) (q j)
  hm : ∀ x u, ∀ j ∈ Icc s n, (∫ y, L x u j y ∂q j) ≤ 1
  hscale : ∀ j ∈ Icc s n, UsesThrough j (fun x => V x j)
  hlaw : ∀ j ∈ Icc s n, UsesThrough j (fun x u => L x u j)

end Irregular
