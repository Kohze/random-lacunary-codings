import CandidateTests

open MeasureTheory Filter Set
noncomputable section
namespace Lacunary

/-- At fixed comparison scales, good i lists the good horizons N of epoch i.
The early score is the mean log likelihood on [D,m_N], and the late score
is the total on [J,N]. A zero likelihood may be coded by χ - 2 for the
early mean and by the minimum of the cap and threshold for the late sum,
shrinking a positive deficit to at most one if necessary. -/
structure HorizonScores (A : Type*) [MeasurableSpace A] where
  good : ℕ → Finset ℕ
  domain : Set ℝ
  borel : MeasurableSet domain
  χ : ℝ
  threshold : ℕ → ℝ
  mean : ℕ → ℕ → ((ℕ → A) × ℝ) → ℝ
  total : ℕ → ℕ → ((ℕ → A) × ℝ) → ℝ
  me : ∀ i N, N ∈ good i → Measurable (mean i N)
  mt : ∀ i N, N ∈ good i → Measurable (total i N)
  block : ∀ i N, N ∈ good i → ∀ x y : ℕ → A, (∀ k, i ≤ k → k ≤ N → x k = y k) →
    ∀ z, mean i N (x,z) = mean i N (y,z) ∧ total i N (x,z) = total i N (y,z)

variable {A : Type*} [MeasurableSpace A] (H : HorizonScores A)

/-- A crossing uses one good horizon. The early test checks them all. -/
def horizonTests : CandidateTests A where
  early n i := ⋂ N ∈ H.good i, {p | |H.mean i N p - H.χ| < 1 / (n + 1 : ℝ)}
  late i := ⋃ N ∈ H.good i, {p | p.2 ∈ H.domain ∧ H.threshold N < H.total i N p}
  me n i := MeasurableSet.iInter fun N => MeasurableSet.iInter fun hN =>
    measurableSet_lt (continuous_abs.measurable.comp
      ((H.me i N hN).sub (measurable_const (a := H.χ)))) measurable_const
  ml i := MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun hN =>
    (H.borel.preimage measurable_snd).inter (measurableSet_lt measurable_const (H.mt i N hN))
  forget := by
    intro n i x y h z
    have eq (N) (hN : N ∈ H.good i) := H.block i N hN x y (fun k hk _ => h k hk) z
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · exact forall_congr' fun N => forall_congr' fun hN => by rw [(eq N hN).1]
    · exact exists_congr fun N => exists_congr fun hN => by rw [(eq N hN).2]

/-- Uniform accuracy of the true mean over the good horizons of each epoch. -/
def accurateMeans (y : ℕ → A) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ N ∈ H.good i, |H.mean i N (y,x) - H.χ| < ε

theorem horizon_early {y : ℕ → A} {x : ℝ} (h : accurateMeans H y x) (n : ℕ) :
    ∀ᶠ i in atTop, (y,x) ∈ (horizonTests H).early n i := by
  filter_upwards [h (1 / (n + 1 : ℝ)) (by positivity)] with i hi
  exact mem_iInter₂.mpr hi

/-- For a fixed separation, apply the nonresonant upper bound and the
resonant deficit at the very horizon witnessing the late crossing. The
resonance class may change with the horizon and the candidate. -/
theorem horizon_exclusion {y : ℕ → A} {x : ℝ}
    (res : ℕ → ℕ → ℝ → ℝ → Prop) (cap : ℕ → ℝ)
    (hdraw : ∀ᶠ i in atTop, ∀ N ∈ H.good i, cap N ≤ H.threshold N)
    (htrue : accurateMeans H y x)
    (hupper : ∀ᶠ i in atTop, ∀ N ∈ H.good i, ∀ z ∈ H.domain,
      ¬ res i N x z → H.total i N (y,z) ≤ cap N)
    {δ η : ℝ} (hη : 0 < η)
    (hgap : ∀ᶠ i in atTop, ∀ N ∈ H.good i, ∀ z ∈ H.domain,
      δ ≤ |z - x| → res i N x z → H.mean i N (y,z) ≤ H.mean i N (y,x) - η) :
    ∃ n, ∀ᶠ i in atTop, ∀ z : ℝ, δ ≤ |z - x| →
      (y,z) ∈ (horizonTests H).late i → (y,z) ∉ (horizonTests H).early n i := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hη)
  refine ⟨n, ?_⟩
  filter_upwards [hdraw,htrue _ (half_pos hη),hupper,hgap] with i hd ht hu hg
  intro z hz hl he
  obtain ⟨N,hN,hz',hc⟩ := mem_iUnion₂.mp hl
  by_cases hr : res i N x z
  · have hb := (abs_lt.mp (ht N hN)).2
    have he' : |H.mean i N (y,z) - H.χ| < 1 / (n + 1 : ℝ) := mem_iInter₂.mp he N hN
    have ha := (abs_lt.mp he').1
    have hs := hg N hN z hz' hz hr
    linarith
  · exact (not_lt.mpr ((hu N hN z hz' hr).trans (hd N hN))) hc

/-- Countably many separation radii suffice. Each estimate may have
its own exceptional set, but must be uniform in the candidates. -/
theorem horizon_separated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℕ → A) (Z : Ω → ℝ)
    (res : ℕ → ℕ → ℝ → ℝ → Prop) (cap : ℕ → ℝ)
    (hdraw : ∀ᶠ i in atTop, ∀ N ∈ H.good i, cap N ≤ H.threshold N)
    (htrue : ∀ᵐ ω ∂μ, accurateMeans H (Y ω) (Z ω))
    (hupper : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ∀ N ∈ H.good i, ∀ z ∈ H.domain,
      ¬ res i N (Z ω) z → H.total i N (Y ω,z) ≤ cap N)
    (hgap : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop,
      ∀ N ∈ H.good i, ∀ z ∈ H.domain, 1 / (m + 1 : ℝ) ≤ |z - Z ω| →
        res i N (Z ω) z → H.mean i N (Y ω,z) ≤ H.mean i N (Y ω,Z ω) - η) :
    ∀ᵐ ω ∂μ, ∀ z, z ≠ Z ω → ∃ n, ∀ᶠ i in atTop,
      (Y ω,z) ∈ (horizonTests H).late i → (Y ω,z) ∉ (horizonTests H).early n i := by
  filter_upwards [htrue,hupper,ae_all_iff.mpr hgap] with ω ht hu hg
  intro z hz
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hz))
  obtain ⟨η,hη,hd⟩ := hg m
  obtain ⟨n,hn⟩ := horizon_exclusion H res cap hdraw ht hu hη hd
  exact ⟨n, hn.mono fun _ hi => hi z hm.le⟩

end Lacunary
