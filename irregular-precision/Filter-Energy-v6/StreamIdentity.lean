import CutPast
import TripleRefresh
import FreshReadout

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
variable {A κ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]

def streamDelta (ψ : ℝ → ℝ) (D : κ → Set ℝ) (g : ℝ → κ)
    (W : A → ℝ → ℝ) (t k : ℕ) (V : (ℕ → ℝ) → ℝ)
    (F : (ℕ → ℝ) → (ℕ → A) → ℝ → ℝ)
    (w : ((ℕ → ℝ) × ℝ) × (ℕ → A)) :=
  spreadChange (logBin ψ D (g (w.1.1 k))) (F w.1.1 w.2)
    (fun u => W (w.2 (t+1)) (exp (V w.1.1 + u) * w.1.1 (t+1))) w.1.2

/-- The prefix depends only on data through t, the next likelihood uses
    the multiplier and letter at t+1, and the reset reads the bin at k. -/
theorem stream_identity (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] {t k : ℕ} (hkt : t+1 < k)
    (S : Finset A) (hs : ∀ᵐ y ∂q (t+1), y ∈ S)
    (T : Finset κ) (D : κ → Set ℝ) (g : ℝ → κ)
    (hg : ∀ᵐ y ∂p k, g y ∈ T) (ht : ∀ i ∈ T, MeasurableSet {x | g x = i})
    (a b : ℝ) (ρ ψ : ℝ → ℝ)
    (hd : ∀ i ∈ T, (p k).real {x | g x = i} = ∫ y in D i, ψ y)
    (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : p (t+1) = (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (W : A → ℝ → ℝ) (V : (ℕ → ℝ) → ℝ) (hV : UsesThrough t V)
    (F : (ℕ → ℝ) → (ℕ → A) → ℝ → ℝ)
    (hF : ∀ x x' y y', (∀ i, i ≤ t → x i = x' i) → (∀ i, i ≤ t → y i = y' i) →
      F x y = F x' y') :
    let ν := ((Measure.infinitePi p).prod (volume : Measure ℝ)).prod (Measure.infinitePi q)
    let Z := streamDelta ψ D g W t k V F
    Integrable (fun w => Z w ^ 2) ν →
    (∫ w, Z w ^ 2 ∂ν) = ∫ x, ∫ y, ∑ c ∈ S,
      (q (t+1)).real {c} * freshSquare a b ρ ψ T D (W c) (F x y) (V x)
      ∂Measure.infinitePi q ∂Measure.infinitePi p := by
  intro ν Z hi
  refine (triple_refresh p q (t+1) k hi).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  refine Eq.trans ?_ (fresh_readout (p (t+1)) (p k) (q (t+1)) S hs T D g hg ht a b ρ ψ
    hd hr hn hm W (F x y) (V x))
  apply integral_congr_ae
  filter_upwards with c
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with u
  let x' := Function.update (Function.update x k v) (t+1) u
  let y' := Function.update y (t+1) c
  have hx (i : ℕ) (hi : i ≤ t) : x' i = x i := by
    simp [x',show i ≠ t+1 by omega,show i ≠ k by omega]
  have hy (i : ℕ) (hi : i ≤ t) : y' i = y i := by
    simp [y',show i ≠ t+1 by omega]
  have hk : x' k = v := by simp [x',hkt.ne']
  have hj : x' (t+1) = u := by simp [x']
  have hc : y' (t+1) = c := by simp [y']
  apply integral_congr_ae
  filter_upwards with z
  change (spreadChange (logBin ψ D (g (x' k))) (F x' y')
    (fun w => W (y' (t+1)) (exp (V x' + w) * x' (t+1))) z)^2 = _
  rw [hk,hF x' x y' y hx hy,hV x' x hx,hj,hc]

end Irregular
