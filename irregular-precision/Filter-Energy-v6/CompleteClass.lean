import ClassSpread
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

structure ClassPath (A : Type*) [MeasurableSpace A] {s n : ℕ} (hsn : s ≤ n) (r : ℤ) where
  f : ℝ → ℝ
  K : ℝ → ℝ
  L : ℝ → ℕ → A → ℝ
  V : ℕ → ℝ
  G : ℝ
  B : ℝ
  D : ℝ
  E : Set (ℝ × (ℕ → A))
  x : ℕ → A
  z : ℝ
  hf : ∀ u, 0 ≤ f u
  hfm : Measurable f
  hf₂ : Integrable (fun u => f u^2)
  hl : ∀ i, Measurable fun w : ℝ × A => L w.1 i w.2
  hn : ∀ u, ∀ i ∈ Icc s n, ∀ y, 0 ≤ L u i y ∧ L u i y ≤ D
  hk : ∀ u, 0 ≤ K u
  hkm : Measurable K
  hk₂ : Integrable (fun u => K u^2)
  hE : E ⊆ finalClass L hsn V G r
  hme : MeasurableSet E

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

namespace ClassPath

variable (p : ClassPath A hsn r)

def output := spread p.K (classOutput p.f p.L s n p.V p.B p.E p.x) p.z
def online (j : ℕ) (u : ℝ) :=
  cutDensity p.f p.L s j (prefixCap p.V p.G p.B r) (u,p.x)
def start := spread p.K (p.online s) p.z
def delta (j : ℕ) := spreadChange p.K (p.online j)
  (fun u => p.L u (j+1) (p.x (j+1))) p.z

end ClassPath

/-- No independence among increments is assumed. The law has to give
    the specified start and innovation second moments separately. -/
theorem completed_class (μ : Measure Ω) (P : Ω → ClassPath A hsn r)
    {C J : ℝ} (hc : 0 ≤ C)
    (hy : Measurable fun ω => (P ω).output)
    (ha : Integrable (fun ω => (P ω).start ^ 2) μ)
    (ha' : (∫ ω, (P ω).start ^ 2 ∂μ) ≤ C)
    (hz : ∀ j ∈ Ico s n, Integrable (fun ω => (P ω).delta j ^ 2) μ)
    (hz' : ∀ j ∈ Ico s n, (∫ ω, (P ω).delta j ^ 2 ∂μ) ≤ J) :
    Integrable (fun ω => (P ω).output ^ 2) μ ∧
    (∫ ω, (P ω).output ^ 2 ∂μ) ≤ (((n-s:ℕ):ℝ)+1)^2 * max C J := by
  refine block_square μ (s:=s) (n:=n) (A:=fun ω => (P ω).start)
    (Z:=fun j ω => (P ω).delta j) (hc.trans (le_max_left C J)) hy ?_
    ha (ha'.trans (le_max_left _ _)) hz (fun j hj => (hz' j hj).trans (le_max_right _ _))
  filter_upwards with ω
  let p := P ω
  exact class_spread hsn p.V p.G p.B r p.hf p.hfm p.hf₂ p.hl p.hn
    p.hk p.hkm p.hk₂ p.hE p.hme p.x p.z

end Irregular
