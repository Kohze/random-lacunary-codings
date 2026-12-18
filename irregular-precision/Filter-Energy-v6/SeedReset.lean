import PairReset
import ReadingUnit

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {ι : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]

theorem Report.kernel_joint (r : Report m ι) : Measurable (Function.uncurry r.kernel) := by
  let E := fun i => {v | r.readout.g v = i}
  let F := fun i => logBin r.ψ E i
  let H := fun i => ({z : ℝ × ℝ | r.readout.g z.1 = i}).indicator (fun z => F i z.2)
  have he : Function.uncurry r.kernel = fun z => ∑ i ∈ r.readout.T, H i z := by
    funext z
    rw [sum_eq_single_of_mem _ (r.readout.hg z.1)]
    · exact (Set.indicator_of_mem (show z ∈ {w : ℝ × ℝ | r.readout.g w.1 = r.readout.g z.1}
        from rfl) (fun w => F (r.readout.g z.1) w.2)).symm
    intro i _ hne
    exact Set.indicator_of_notMem (show z ∉ {w : ℝ × ℝ | r.readout.g w.1 = i} from
      Ne.symm hne) _
  rw [he]
  apply Finset.measurable_fun_sum
  intro i hi
  have ht := r.readout.ht i hi
  have hm : Measurable (F i) := ((logDensity_measurable r.hp).indicator
    (ht.preimage Real.measurable_exp)).div_const _
  exact (hm.comp measurable_snd).indicator (ht.preimage measurable_fst)

private theorem seed_spread (r : Report m ι) (x : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable f) (hn : ∀ u, 0 ≤ f u)
    (hm : (∫ u, f u) ≤ 1) :
    (∀ z, 0 ≤ spread (r.kernel x) f z) ∧
    Integrable (spread (r.kernel x) f) ∧
    (∫ z, spread (r.kernel x) f z) ≤ 1 ∧
    (m.real {v | r.readout.g v = r.readout.g x} ≠ 0 →
      (∫ z, spread (r.kernel x) f z) = ∫ u, f u) := by
  have ht := r.readout.ht _ (r.readout.hg x)
  have hk := bin_density_mass volume (logDensity_measurable r.hp) (logDensity_integrable r.hi)
    (fun u => mul_nonneg (exp_pos _).le (r.hn _)) (ht.preimage Real.measurable_exp)
  refine ⟨fun z => integral_nonneg (fun u => mul_nonneg (hk.2.1 (z-u)) (hn u)),?_⟩
  by_cases h : m.real {v | r.readout.g v = r.readout.g x} = 0
  · have he : (∫ v in {v | r.readout.g v = r.readout.g x}, r.ψ v) = 0 := by
      have hh := report_integral r.hp r.hn r.hm ht (fun _ => 1)
      simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul,h] using hh.symm
    have hz : r.kernel x = fun _ => 0 := by
      funext u
      unfold Report.kernel logBin binDensity
      rw [log_bin_mass r.ha r.hs ht,he,div_zero]
    have hz' : spread (r.kernel x) f = fun _ => 0 := by
      funext v
      simp [hz,spread]
    rw [hz']
    exact ⟨integrable_zero _ _ _, by simp, fun h' => (h' h).elim⟩
  have hu : (∫ u, r.kernel x u) = 1 := reading_unit r.readout r.ha r.hp r.hn r.hs r.hm h
  have ha := spread_mass hk.1 hk.2.2.1 hu hf hi
  exact ⟨ha.1,ha.2.trans_le hm,fun _ => ha.2⟩

variable {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)] {j : ℕ}

/-- Convolve the pre-reset density with the log kernel of the reported bin. -/
def seedReset (r : Report (p j) ι) (f : Scales → ℝ → ℝ) (x : Scales) :=
  spread (r.kernel (x j)) (f x)

/-- The incoming law remains normalized almost surely. Pointwise the
    density can have smaller mass, in particular on null report fibers.
    This conclusion does not require independence of f from coordinate j. -/
theorem seed_reset (r : Report (p j) ι) {f : Scales → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hn : ∀ x u, 0 ≤ f x u)
    (hi : ∀ x, Integrable (f x)) (hm : ∀ x, (∫ u, f x u) ≤ 1)
    (he : ∀ᵐ x ∂Measure.infinitePi p, (∫ u, f x u) = 1) :
    Measurable (Function.uncurry (seedReset r f)) ∧
    (∀ x u, 0 ≤ seedReset r f x u) ∧
    (∀ x, Integrable (seedReset r f x)) ∧
    (∀ x, (∫ u, seedReset r f x u) ≤ 1) ∧
    (∀ᵐ x ∂Measure.infinitePi p, (∫ u, seedReset r f x u) = 1) := by
  have h (x : Scales) := seed_spread r (x j) (f:=f x)
    (hf.comp measurable_prodMk_left) (hi x) (hn x) (hm x)
  refine ⟨?_,fun x => (h x).1,fun x => (h x).2.1,fun x => (h x).2.2.1,?_⟩
  · have hj : Measurable fun z : (Scales × ℝ) × ℝ =>
        r.kernel (z.1.1 j) (z.1.2-z.2) * f z.1.1 z.2 :=
      (r.kernel_joint.comp (((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hj.stronglyMeasurable.integral_prod_right'.measurable
  filter_upwards [he,(measurePreserving_eval_infinitePi p j).quasiMeasurePreserving.ae
    (reading_nonnull r.readout)] with x hx hbin
  exact ((h x).2.2.2 hbin).trans hx

end Irregular
