import EpochCount
import EpochSum
import UniformClock
import StreamConstructor

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Nonempty terminal windows, after discarding the finite initial
    epochs on which the chosen fresh increment may have length zero. -/
structure WindowSchedule where
  P : ℕ → Calendar
  epoch : ℕ → ℕ
  s : ℕ → ℕ
  t : ℕ → ℕ
  n : ℕ → ℕ → ℕ
  δ : ℝ
  r : ℝ
  geom : EpochGeometry epoch s t δ
  hr : 0 ≤ r
  hr' : r < 1
  profile : ∀ i, DyadicProfile (P i) (epoch i) (fun k => (n i k : ℝ)) r
  previous : ∀ i, ∀ k ∈ (P i).test.K, 1 ≤ n i k ∧ n i k < s i
  first : ∀ i, ∀ j ∈ (P i).test.J.times, t i ≤ j
  enough : ∀ i, 1 ≤ δ * (2:ℝ)^(epoch i)

def width (p : WindowSchedule) (i : ℕ) := ⌊p.δ * (2:ℝ)^(p.epoch i)⌋₊
def scale (p : WindowSchedule) (τ : ℝ) (i : ℕ) := τ * √(width p i : ℝ)
def buffer (p : WindowSchedule) (i : ℕ) := (2:ℝ) ^ ((p.epoch i : ℝ) * (9/20))
def scaleFloor (p : WindowSchedule) (τ : ℝ) := τ * √(p.δ / 4)

theorem width_bounds (p : WindowSchedule) (i : ℕ) :
    0 < width p i ∧ width p i ≤ p.t i := by
  have hδ := p.geom.small
  have h := p.geom.lower i
  refine ⟨Nat.floor_pos.mpr (p.enough i), ?_⟩
  have hd : p.δ * (2:ℝ)^(p.epoch i) ≤ (p.t i : ℝ) := by
    refine (mul_le_of_le_one_left (by positivity) (by linarith : p.δ ≤ 1)).trans ?_
    exact_mod_cast h
  exact Nat.floor_le_of_le hd

theorem scaleFloor_pos (p : WindowSchedule) {τ : ℝ} (hτ : 0 < τ) :
    0 < scaleFloor p τ := by
  have h := p.geom.pos
  unfold scaleFloor
  positivity

theorem scale_lower (p : WindowSchedule) {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    scaleFloor p τ * √((2:ℝ)^(p.epoch i+1)) ≤ scale p τ i := by
  have h := p.geom.pos
  have h₁ : 1 ≤ (width p i : ℝ) := by exact_mod_cast (width_bounds p i).1
  have h₂ : p.δ * (2:ℝ)^(p.epoch i) < (width p i : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  unfold scaleFloor scale
  rw [mul_assoc, ← Real.sqrt_mul (by positivity), pow_succ]
  apply mul_le_mul_of_nonneg_left _ hτ.le
  apply Real.sqrt_le_sqrt
  linarith

theorem schedule_prior (p : WindowSchedule) (i : ℕ) :
    ∀ k ∈ (p.P i).test.K, (p.P i).prev k ≤ p.n i k ∧
      ∀ t ∈ ((p.P i).test.W k).times, t ≤ p.n i k := by
  intro k hk
  have hp := (p.profile i).prior k hk
  exact ⟨by exact_mod_cast hp _ (mem_insert_self _ _),
    fun t ht => by exact_mod_cast hp t (mem_insert_of_mem ht)⟩

theorem prior_gap (p : WindowSchedule) (i : ℕ) :
    ∀ k ∈ (p.P i).test.K, ∀ j ∈ ((p.P i).test.W k).times, j ≤ p.t i - width p i := by
  intro k hk j hj
  have h := (schedule_prior p i k hk).2 j hj
  have h' := (p.previous i k hk).2
  have hg : p.s i ≤ p.t i - width p i + 1 := p.geom.fresh_start i
  omega

theorem schedule_separated (p : WindowSchedule) (i : ℕ) : separated (p.P i).test :=
  separated_of_gap _ (p.t i) (width p i)
    (by have h := width_bounds p i; omega) (prior_gap p i) (p.first i)

theorem schedule_margins (p : WindowSchedule) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun i => buffer p i / scale p τ i :=
  summable_epoch_margin p.geom.bound (scaleFloor_pos p hτ) (fun _ => rfl) (scale_lower p hτ)

end Irregular
