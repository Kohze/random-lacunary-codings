import CycleCutoffs
import CycleBudget
import ScaleTail

open Real Set Finset
noncomputable section
namespace Lacunary

/-- Integrated intensity in log time, for a = r₁ log N and b = r₂ log N. -/
def movingHazard (G : CycleWindow) (w : ℝ → ℝ) :=
  (∫ v in log G.a..log G.b, w v) / log 2

def gridSite (G : CycleWindow) (i : ℕ) : ℝ := G.a + i*G.μ
def cycleWeight (G : CycleWindow) (w : ℝ → ℝ) (i : ℕ) : ℝ :=
  G.μ / log 2 * (w (log (gridSite G i)) / gridSite G i)

/-- Deterministic schedule hypotheses at one test window. The
derivative and size bounds extend past the right endpoint. -/
structure WindowSchedule (G : CycleWindow) (w : ℝ → ℝ) where
  w' : ℝ → ℝ
  D : ℝ
  M : ℝ
  C : ℝ
  hw : Continuous w
  ha : 0 < G.a
  span : 4*G.d ≤ G.b-G.a
  inner : G.m = cycleCount G.a (G.b-4*G.d) G.μ
  outer : G.n = cycleCount G.a (G.b+4*G.d) G.μ
  hD : 0 ≤ D
  hM : 0 ≤ M
  hC : 4 ≤ C
  high : (2*C)^2 ≤ log G.a
  correction : |ouConstant| ≤ √(log G.a)
  size : ∀ s ∈ Icc G.a (G.b+5*G.d), |w (log s)| ≤ M
  deriv : ∀ s ∈ Icc G.a (G.b+5*G.d),
    HasDerivAt w (w' (log s)) (log s) ∧ |w' (log s)| ≤ D
  growth : ∀ s ∈ Icc G.a (G.b+4*G.d), 1 ≤ w (log s) ∧ w (log s) ≤ log s
  change : ∀ s ∈ Icc G.a (G.b+4*G.d), |G.shift| ≤ C / (4 * log s)

namespace WindowSchedule
variable {G : CycleWindow} {w : ℝ → ℝ} (S : WindowSchedule G w)

def quad : ℝ :=
  ((G.n:ℝ)*((S.D+S.M)/G.a^2*G.μ^2) + S.M/G.a*(5*G.d)) / log 2

def rel : ℝ := 10*(S.C/√(log G.a))
def bound : ℝ := (1+S.rel)*(G.μ / log 2 * (S.M/G.a))
def error : ℝ := hazardError (movingHazard G w) S.quad S.rel

theorem rel_nonneg : 0 ≤ S.rel := by
  have hc : 0 ≤ S.C := by linarith [S.hC]
  unfold rel
  positivity

theorem bound_nonneg : 0 ≤ S.bound := by
  have h := S.rel_nonneg
  have hμ := G.step
  have ha := S.ha
  have hm := S.hM
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  unfold bound
  positivity

theorem weight_sum (k : ℕ) (hk : k = G.m ∨ k = G.n) :
    |(∑ i ∈ range k, cycleWeight G w i) - movingHazard G w| ≤ S.quad :=
  G.cutoff_hazard S.hw S.ha S.span S.inner S.outer S.hD S.hM S.size S.deriv k hk

include S in
theorem site_range (i : ℕ) (hi : i < G.n) :
    gridSite G i ∈ Icc G.a (G.b+4*G.d) := by
  rw [S.outer] at hi
  have hd := G.step.trans_le G.scale
  have hu := (cycle_count_iff (a := G.a) (z := G.b+4*G.d)
    (by linarith [S.span]) G.step i).mp hi
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) G.step.le),hu⟩

theorem weight_bounds (i : ℕ) (hi : i < G.n) :
    0 ≤ cycleWeight G w i ∧ cycleWeight G w i ≤ G.μ / log 2 * (S.M/G.a) := by
  have h := S.site_range i hi
  have hs := S.ha.trans_le h.1
  have hn : 0 ≤ w (log (gridSite G i)) := by linarith [(S.growth _ h).1]
  have hu := (abs_le.mp (S.size (gridSite G i) ⟨h.1,by
    linarith [h.2,G.scale,G.step]⟩)).2
  have hc := (div_pos G.step (log_pos (by norm_num : (1:ℝ) < 2))).le
  exact ⟨mul_nonneg hc (div_nonneg hn hs.le),
    mul_le_mul_of_nonneg_left (div_le_div₀ S.hM hu S.ha h.1) hc⟩

end WindowSchedule
end Lacunary
