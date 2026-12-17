import CyclePaths
import HazardQuadrature

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

/-- Count the grid locations `a + i*μ` up to and including `z`, when `a ≤ z`. -/
def cycleCount (a z μ : ℝ) : ℕ := ⌊(z-a)/μ⌋₊ + 1

theorem cycle_count_iff {a z μ : ℝ} (haz : a ≤ z) (hμ : 0 < μ) (i : ℕ) :
    i < cycleCount a z μ ↔ a + i*μ ≤ z := by
  rw [cycleCount, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr haz) hμ.le),
    le_div_iff₀ hμ]
  constructor <;> intro h <;> linarith

private lemma cycle_count_endpoint {a z μ : ℝ} (haz : a ≤ z) (hμ : 0 < μ) :
    z < a + cycleCount a z μ * μ ∧ a + cycleCount a z μ * μ ≤ z + μ := by
  have hn := (cycle_count_iff haz hμ (cycleCount a z μ)).not.mp (lt_irrefl _)
  have hl := (cycle_count_iff haz hμ ⌊(z-a)/μ⌋₊).mp (Nat.lt_succ_self _)
  refine ⟨lt_of_not_ge hn, ?_⟩
  unfold cycleCount
  push_cast
  linarith

/-- The gap `b-a` exceeds four displacement scales. The cutoffs include
every grid location at the respective threshold, even in case of equality. -/
theorem cycle_cutoff_bounds {a b μ d : ℝ}
    (hμ : 0 < μ) (hd : μ ≤ d) (hspan : 4*d ≤ b-a) :
    let m := cycleCount a (b-4*d) μ
    let n := cycleCount a (b+4*d) μ
    m ≤ n ∧ a + m*μ + 2*d ≤ b ∧ b + 2*d ≤ a + n*μ ∧
    |a + m*μ - b| ≤ 4*d ∧ |a + n*μ - b| ≤ 5*d ∧ n*μ ≤ b-a+5*d := by
  dsimp only
  have hi := cycle_count_endpoint (a := a) (z := b-4*d) (by linarith) hμ
  have ho := cycle_count_endpoint (a := a) (z := b+4*d) (by linarith) hμ
  refine ⟨?_, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (mul_le_mul_iff_left₀ hμ).mp
  linarith

namespace CycleWindow

/-- Deterministic cycle grid for an interval with adequate slack. Oscillation
of f need only be controlled on the extension through b + 4d. -/
def truncated (a b μ d : ℝ) (f : ℝ → ℝ) (κ η ζ : ℝ)
    (hwide : exp a + 1 ≤ exp b) (hμ : 0 < μ) (hd : μ ≤ d) (hspan : 4*d ≤ b-a)
    (hosc : ∀ x ∈ Icc a (b+4*d), ∀ y ∈ Icc a (b+4*d),
      |x-y| ≤ 3*d → |f x - f y| ≤ ζ) : CycleWindow where
  a := a
  b := b
  μ := μ
  d := d
  m := cycleCount a (b-4*d) μ
  n := cycleCount a (b+4*d) μ
  f := f
  κ := κ
  η := η
  ζ := ζ
  wide := hwide
  step := hμ
  scale := hd
  order := (cycle_cutoff_bounds hμ hd hspan).1
  inner := (cycle_cutoff_bounds hμ hd hspan).2.1
  outer := (cycle_cutoff_bounds hμ hd hspan).2.2.1
  osc := by
    intro i hi s hs hs'
    apply hosc _ ⟨hs.1, by linarith [hs.2]⟩ _ _ hs'
    exact ⟨le_add_of_nonneg_right (by positivity),
      (cycle_count_iff (a := a) (z := b+4*d) (by linarith) hμ i).mp hi⟩

/-- A common quadrature error for either cycle cutoff. Evaluating w
and its derivative through b + 5d covers the entire final integration cell. -/
theorem cutoff_hazard (G : CycleWindow) {w w' : ℝ → ℝ} (hw : Continuous w)
    {D M : ℝ} (ha : 0 < G.a) (hspan : 4*G.d ≤ G.b-G.a)
    (hm : G.m = cycleCount G.a (G.b-4*G.d) G.μ)
    (hn : G.n = cycleCount G.a (G.b+4*G.d) G.μ)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hmax : ∀ x ∈ Icc G.a (G.b+5*G.d), |w (log x)| ≤ M)
    (hder : ∀ x ∈ Icc G.a (G.b+5*G.d),
      HasDerivAt w (w' (log x)) (log x) ∧ |w' (log x)| ≤ D)
    (k : ℕ) (hk : k = G.m ∨ k = G.n) :
    |(∑ i ∈ Finset.range k, G.μ / log 2 * (w (log (G.a+i*G.μ)) / (G.a+i*G.μ))) -
      (∫ v in log G.a..log G.b, w v) / log 2| ≤
      ((G.n:ℝ)*((D+M)/G.a^2*G.μ^2) + M/G.a*(5*G.d)) / log 2 := by
  have hd := G.step.trans_le G.scale
  have hab : G.a ≤ G.b := by linarith
  have hkn : k ≤ G.n := hk.elim (fun h => h ▸ G.order) (fun h => h.le)
  obtain ⟨_,_,_,hl,hu,_⟩ := cycle_cutoff_bounds G.step G.scale hspan
  have herr : |G.a + k*G.μ - G.b| ≤ 5*G.d := by
    rcases hk with h | h
    · rw [h,hm]
      exact hl.trans (by linarith)
    · rw [h,hn]
      exact hu
  have hc : G.a + k*G.μ ≤ G.b+5*G.d :=
    by linarith only [(abs_le.mp herr).2]
  apply le_trans (hazard_quadrature_of_deriv (w' := w') hw k ha hab G.step hD hM
    (fun x hx => hmax x ⟨hx.1, hx.2.trans (max_le (by linarith) hc)⟩)
    (fun x hx => hder x ⟨hx.1, hx.2.trans hc⟩))
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) (by positivity))
      (mul_le_mul_of_nonneg_left herr (by positivity)))
    (log_pos (by norm_num : (1:ℝ) < 2)).le

end CycleWindow
end Lacunary
