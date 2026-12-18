import MaskScore
import Events

open Filter MeasureTheory Finset
noncomputable section
namespace Irregular

/-- One entry of the dyadic series. The test window J may be a proper
    subinterval of the terminal block. -/
structure Test where
  K : Finset ℕ
  W : ℕ → Window
  J : Window
  G : ℕ → ℝ

/-- F contains the earlier information paths. f is the terminal information
    path, and S is the shared log-scale path. -/
structure Trace where
  F : ℕ → ℕ → ℝ
  f : ℕ → ℝ
  S : ℕ → ℝ

def value (T : Test) (x : Trace) := score T.K T.W T.J x.F x.f x.S T.G

/-- Local discrepancies before taking maxima or selecting a subfamily. -/
def Near (T : Test) (x y : Trace) (m : ℝ) : Prop :=
  ∃ (e : ℕ → ℝ) (r : ℝ), (∑ k ∈ T.K, e k) + r ≤ m ∧
    (∀ k ∈ T.K, ∀ t ∈ (T.W k).times,
        |x.F k t - y.F k t| + |x.S t - y.S t| ≤ e k) ∧
    (∀ t ∈ T.J.times, |(x.f t - x.S t) - (y.f t - y.S t)| ≤ r)

theorem near_value {T : Test} {x y : Trace} {m : ℝ} (h : Near T x y m) :
    |value T x - value T y| ≤ m := by
  obtain ⟨e,r,hb,he,hr⟩ := h
  exact (score_stable T.K T.W T.J (G := T.G) (G' := T.G)
    (e := e) (by simpa only [sub_sub_sub_cancel_right] using he) hr).trans hb

def Selected (T : Test) (x : Trace) (b : ℝ) : Prop :=
  ∃ (L : Finset ℕ) (u : ℕ → ℕ) (t : ℕ), L ⊆ T.K ∧
    (∀ k ∈ L, u k ∈ (T.W k).times) ∧ t ∈ T.J.times ∧
    b + x.S t + (∑ k ∈ L, max (x.S (u k) - T.G k) 0) <
      x.f t + ∑ k ∈ L, x.F k (u k)

theorem selection_iff (T : Test) (x : Trace) (b : ℝ) :
    Selected T x b ↔ b < value T x :=
  (crossing_iff_selection T.K T.W T.J x.F x.f x.S T.G b).symm

def Negative (T : Test) (x : Trace) (b : ℝ) : Prop :=
  ∀ t ∈ T.J.times,
    (∑ k ∈ T.K, profit (T.W k) (x.F k) x.S (T.G k)) + (x.f t - x.S t) < -b

theorem negative_iff (T : Test) (x : Trace) (b : ℝ) :
    Negative T x b ↔ value T x < -b := by
  unfold value score
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := peak_witness T.J (fun j => x.f j - x.S j)
    rw [he]
    exact h t ht
  · intro h t ht
    exact lt_of_le_of_lt (add_le_add_right (le_peak T.J (fun j => x.f j - x.S j) ht) _) h

variable {Ω : Type*} [MeasurableSpace Ω]

def hits (T : ℕ → Test) (Y : ℕ → Ω → Trace) (i : ℕ) : Set Ω :=
  {ω | 0 < value (T i) (Y i ω)}

/-- Margin alternative for an actual trace X coupled to a comparison trace Y.
    This result proves the selection and negative-prefix alternatives, not a
    statement about absolute continuity of an output process. -/
theorem coupled_margins (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℕ → Test) (X Y : ℕ → Ω → Trace) (m : ℕ → ℝ)
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, Near (T i) (X i ω) (Y i ω) (m i))
    (he : ∀ i, MeasurableSet (hits T Y i))
    (hs : Summable fun i => μ.real {ω | |value (T i) (Y i ω)| ≤ 3 * m i})
    {C : ℝ}
    (h2 : ∀ a b : ℕ, let S := Finset.Ico a b
                      let mass := ∑ i ∈ S, μ.real (hits T Y i)
                      (∑ i ∈ S, ∑ j ∈ S, μ.real (hits T Y i ∩ hits T Y j)) ≤
                        mass^2 + C * mass) :
    ∀ᵐ ω ∂μ,
      ((Summable fun i => μ.real (hits T Y i)) →
        ∀ᶠ i in atTop, Negative (T i) (X i ω) (2 * m i)) ∧
      ((¬ Summable fun i => μ.real (hits T Y i)) →
        ∃ᶠ i in atTop, Selected (T i) (X i ω) (2 * m i)) := by
  have hts := hs.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hts
  filter_upwards [hc, ae_eventually_notMem hts,
    frequent_iff_divergent_of_second_moment μ (hits T Y) he h2] with ω hc' hs' hh
  have hb := hc'.and hs'
  constructor
  · intro h
    have hf : ∀ᶠ i in atTop, ω ∉ hits T Y i :=
      not_frequently.mp (fun hf => hh.mp hf h)
    filter_upwards [hb, hf] with i hp hi
    have h1 := abs_le.mp (near_value hp.1)
    have h2' : ¬ |value (T i) (Y i ω)| ≤ 3 * m i := hp.2
    have hi' : value (T i) (Y i ω) ≤ 0 := le_of_not_gt hi
    rw [abs_of_nonpos hi'] at h2'
    exact (negative_iff _ _ _).mpr (by linarith)
  · intro h
    refine ((hh.mpr h).and_eventually hb).mono ?_
    rintro i ⟨hi,hc'',hs''⟩
    have h1 := abs_le.mp (near_value hc'')
    have h2' : ¬ |value (T i) (Y i ω)| ≤ 3 * m i := hs''
    have hi' : 0 < value (T i) (Y i ω) := hi
    rw [abs_of_pos hi'] at h2'
    exact (selection_iff _ _ _).mpr (by linarith)

end Irregular
