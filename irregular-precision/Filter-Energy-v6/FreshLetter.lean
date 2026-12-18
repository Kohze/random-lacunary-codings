import RealInnovation
import ClassHistory

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {Ω κ A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A]
    {a b R G : ℝ} {ρ ψ : ℝ → ℝ} {T : Finset κ} {D : κ → Set ℝ}

/-- The fresh letter, bin, multiplier and evaluation coordinate are integrated
    explicitly. This is an iterated integral under product weights. -/
def freshSquare (a b : ℝ) (ρ ψ : ℝ → ℝ) (T : Finset κ) (D : κ → Set ℝ)
    (W f : ℝ → ℝ) (v : ℝ) :=
  ∑ i ∈ T, (∫ y in D i, ψ y) *
    ∫ x in Set.Ioc a b, ∫ z, ρ x *
      (spreadChange (binDensity volume (logDensity ψ) (exp ⁻¹' D i))
        f (fun u => W (exp (v+u)*x)) z)^2

theorem fresh_square_eq (a b : ℝ) (ρ ψ : ℝ → ℝ) (T : Finset κ) (D : κ → Set ℝ)
    (W f : ℝ → ℝ) (v : ℝ) :
    freshSquare a b ρ ψ T D W f v = freshCost a b ρ ψ T D
      (fun y => ((W y - 1:ℝ):ℂ)) (fun u => (f u:ℂ)) v := by
  simp only [freshSquare,freshCost,binResponse,squareResponse,real_innovation]

theorem fresh_letter_average (S : Finset A) (w : A → ℝ) (hw : ∀ y ∈ S, 0 ≤ w y)
    (W : A → ℝ → ℝ) (U : A → ℝ)
    (hc : ∀ y ∈ S, FreshBound a b ρ ψ T D (fun v => ((W y v - 1:ℝ):ℂ)) R G (U y))
    (μ : Measure Ω) [SFinite μ]
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    {s t : ℕ} (hst : s ≤ t) (V : Ω → ℕ → ℝ) (B : Ω → ℝ) (r : ℝ)
    (hv : ∀ j, Measurable fun ω => V ω j) (hB : Measurable B)
    (L : Ω → ℝ → ℕ → A → ℝ)
    (hl : ∀ j, Measurable fun z : (Ω × ℝ) × A => L z.1.1 z.1.2 j z.2)
    (hn : ∀ ω u, ∀ j ∈ Icc s t, ∀ y, 0 ≤ L ω u j y)
    (hi : ∀ ω u, ∀ j ∈ Icc s t, Integrable (L ω u j) (p j))
    (hm : ∀ ω u, ∀ j ∈ Icc s t, (∫ y, L ω u j y ∂p j) ≤ 1)
    {f : Ω → ℝ → ℝ} (hf : ∀ ω u, 0 ≤ f ω u) (hfm : Measurable (Function.uncurry f))
    (hf₂ : Integrable (fun z : Ω × ℝ => f z.1 z.2 ^ 2) (μ.prod volume))
    (hz : ∀ ω u, u ∉ Set.Icc (-R) R → f ω u = 0) :
    let F := fun (ω : Ω) (x : ℕ → A) (u : ℝ) =>
      cutDensity (f ω) (L ω) s t (prefixCap (V ω) G (B ω) r) (u,x)
    (∑ y ∈ S, w y * ∫ ω, ∫ x, freshSquare a b ρ ψ T D (W y) (F ω x) (V ω t)
        ∂Measure.infinitePi p ∂μ) ≤
      (∑ y ∈ S, w y * U y) * exp r * ∫ ω, ∫ u, f ω u ^ 2 ∂volume ∂μ := by
  intro F
  rw [Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro y hy
  simp only [fresh_square_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [mul_assoc,F] using
      (class_history (hc y hy) μ p hst V B r hv hB L hl hn hi hm hf hfm hf₂ hz).2.2)
    (hw y hy)

end Irregular
