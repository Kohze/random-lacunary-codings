import OnlinePath
import DirectResponse

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

/-- Convolution by a nonnegative subprobability kernel contracts the
    squared norm. In particular a null bin requires no normalization. -/
theorem spread_square_bound {K f : ℝ → ℝ}
    (hp : ∀ y, 0 ≤ K y) (hkm : Measurable K) (hk₂ : Integrable (fun u => K u^2))
    (hk : Integrable K) (hm : (∫ y, K y) ≤ 1)
    (hf : Measurable f) (hi : Integrable (fun u => f u^2)) :
    Integrable (fun z => (spread K f z)^2) ∧
      (∫ z, (spread K f z)^2) ≤ ∫ u, f u^2 := by
  let F := fun u => (f u:ℂ)
  have hF : Measurable F := Complex.measurable_ofReal.comp hf
  have he (u) : ‖F u‖^2 = f u^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hi' : Integrable (fun u => ‖F u‖^2) := by simpa only [he] using hi
  obtain ⟨hj,hg,hg'⟩ := kernel_majorant hF hkm hp hi' hk
  have hle : (fun z => (spread K f z)^2) ≤ᵐ[volume]
      fun z => ∫ u, ‖F u‖^2 * K (z-u) := by
    filter_upwards [hj] with z hz
    have hi₀ := spread_int z hkm hk₂ hf hi
    have eq : logSignal (shiftedInput F K z) (fun _ => 1) 0 1 =
        fun u => ((K (z-u)*f u:ℝ):ℂ) := by
      funext u
      simp [logSignal,shiftedInput,F,mul_comm]
    have ht : Integrable (logSignal (shiftedInput F K z) (fun _ => 1) 0 1) := by
      rw [eq]
      exact hi₀.ofReal
    have hd := direct_response 0 z 1 hp hk hm (H:=1) (fun _ => norm_one.le) hz ht
    rw [eq,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs,one_pow,one_mul] at hd
    exact hd
  have hme : Measurable (spread K f) := by
    have hu : Measurable fun z : ℝ × ℝ => K (z.1-z.2)*f z.2 := by fun_prop
    exact hu.stronglyMeasurable.integral_prod_right'.measurable
  have hint : Integrable (fun z => (spread K f z)^2) := by
    refine hg.mono' (hme.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨hint, (integral_mono_ae hint hg hle).trans ?_⟩
  rw [hg']
  simp only [he]
  exact mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) hm

/-- Uniform in the word, the cap and the class index. The first step
    needs only the likelihood bound and no fresh multiplier argument. -/
theorem start_bound {A : Type*} [MeasurableSpace A] {s n : ℕ} {hsn : s ≤ n} {r : ℤ}
    (p : ClassPath A hsn r) (hk : Integrable p.K) (hm : (∫ y, p.K y) ≤ 1) :
    Integrable (fun z => (spread p.K (p.online s) z)^2) ∧
      (∫ z, (spread p.K (p.online s) z)^2) ≤ p.D^2 * ∫ u, p.f u^2 := by
  have hme : Measurable (p.online s) :=
    (cut_measurable p.hfm p.hl s s (prefixCap p.V p.G p.B r)).comp measurable_prodMk_right
  have hle (u) : (p.online s u)^2 ≤ p.D^2 * p.f u^2 := by
    rw [← mul_pow]
    have hc := fun v y => p.hn v s (mem_Icc.mpr ⟨le_rfl,hsn⟩) y
    exact pow_le_pow_left₀ (p.online_pos hsn u)
      (cut_first s _ p.hf (L:=p.L) (fun v y => (hc v y).1) (fun v y => (hc v y).2) (u,p.x)) 2
  have hi := p.hf₂.const_mul (p.D^2)
  have hj : Integrable (fun u => (p.online s u)^2) := by
    refine hi.mono' (hme.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle u
  obtain ⟨ht,hu⟩ := spread_square_bound p.hk p.hkm p.hk₂ hk hm hme hj
  rw [← integral_const_mul]
  exact ⟨ht,hu.trans (integral_mono hj hi hle)⟩

end Irregular
