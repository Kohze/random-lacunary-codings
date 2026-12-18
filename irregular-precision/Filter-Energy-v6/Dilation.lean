import WaveResponse
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Irregular

/-- Replicating an integrable period over a whole number of tiles. -/
private theorem period_tiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (pg : Function.Periodic g 1)
    (hg : IntervalIntegrable g volume 0 1) (N : ℕ) :
    IntervalIntegrable g volume 0 N ∧
      (∫ y in (0:ℝ)..N, g y) = (N:ℝ) • ∫ y in (0:ℝ)..1, g y := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp : Function.Periodic g (N:ℝ) := by simpa only [mul_one] using pg.nat_mul N
    have he : (fun y => g (y+N)) = g := funext hp
    have ht : IntervalIntegrable g volume N (N+1) := by
      have hh : IntervalIntegrable (fun y => g (y+N)) volume 0 1 := he.symm ▸ hg
      simpa only [zero_add, add_comm (1:ℝ)] using
        (IntervalIntegrable.comp_add_right_iff (f:=g) (c:=(N:ℝ)) (by finiteness)).mp hh
    have hi : (∫ y in (N:ℝ)..(N+1), g y) = ∫ y in (0:ℝ)..1, g y := by
      simpa only [he,zero_add, add_comm (1:ℝ)] using
        (intervalIntegral.integral_comp_add_right (a:=0) (b:=1) g (N:ℝ)).symm
    rw [Nat.cast_add_one]
    refine ⟨ih.1.trans ht,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 ht,hi,ih.2,add_smul,one_smul]

private theorem period_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (pg : Function.Periodic g 1)
    (hg : IntegrableOn g (Set.Ioc 0 1) volume) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    IntegrableOn (fun y => g (d*y)) (Set.Ioc 0 R) volume := by
  obtain ⟨N,hN⟩ := exists_nat_gt (d*R)
  have ht := (period_tiles pg ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mpr hg) N).1
  have hm : IntervalIntegrable g volume 0 (d*R) := by
    apply ht.mono_set
    rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ d*R), Set.uIcc_of_le (Nat.cast_nonneg N)]
    exact Set.Icc_subset_Icc le_rfl hN.le
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
  simpa only [zero_div,mul_div_cancel_left₀ _ hd.ne'] using hm.comp_mul_left (c:=d)

/-- A positive dilation sends one-period L² data into L² on any bounded
    positive interval. No pointwise measurability representative is needed. -/
theorem periodic_dilation_memLp {g : ℝ → ℂ} (pg : Function.Periodic g 1)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    MemLp (fun y => g (d*y)) 2 (volume.restrict (Set.Ioc 0 R)) := by
  have hi := period_integrable pg (hg.integrable one_le_two) hR hd
  apply (memLp_two_iff_integrable_sq_norm hi.1).mpr
  exact period_integrable (pg.comp (fun z => ‖z‖^2))
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg) hR hd

/-- The number of periods may depend on the multiplier, but not on g. -/
theorem periodic_dilation_bound {g : ℝ → ℂ} (pg : Function.Periodic g 1)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    {N : ℕ} (hN : d*R ≤ N) :
    (∫ y in Set.Ioc 0 R, ‖g (d*y)‖^2) ≤
      d⁻¹ * ((N:ℝ) * ∫ y in (0:ℝ)..1, ‖g y‖^2) := by
  let w (y : ℝ) := ‖g y‖^2
  have hw : IntervalIntegrable w volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  have ht := period_tiles (g:=w) (pg.comp (fun z => ‖z‖^2)) hw N
  change (∫ y in Set.Ioc 0 R, w (d*y)) ≤ d⁻¹ * ((N:ℝ) * ∫ y in (0:ℝ)..1, w y)
  rw [← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_comp_mul_left w hd.ne',mul_zero,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
  refine (intervalIntegral.integral_mono_interval le_rfl (mul_pos hd hR).le hN
    (ae_of_all _ (fun _ => sq_nonneg _)) ht.1).trans_eq ?_
  exact ht.2

private theorem response_distance {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {g h : ℝ → ℂ}
    {s x : ℝ} (hg : MemLp (fun y => g (exp s*x*y)) 2 (volume.restrict (Set.Ioc 0 R)))
    (hh : MemLp (fun y => h (exp s*x*y)) 2 (volume.restrict (Set.Ioc 0 R))) :
    ‖response R f g s x - response R f h s x‖ ≤
      √(∫ y in Set.Ioc 0 R, ‖g (exp s*x*y) - h (exp s*x*y)‖^2) *
      √(∫ y in Set.Ioc 0 R, ‖f y‖^2) := by
  let w := fun y => g (exp s*x*y) - h (exp s*x*y)
  have hw : MemLp w 2 (volume.restrict (Set.Ioc 0 R)) := hg.sub hh
  have he : response R f g s x - response R f h s x = ∫ y in Set.Ioc 0 R, w y * f y := by
    simp only [response,intervalIntegral.integral_of_le hR.le,w,sub_mul]
    exact (integral_sub (hg.integrable_mul hf) (hh.integrable_mul hf)).symm
  rw [he]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul]
  have hh' := integral_mul_norm_le_Lp_mul_Lq (f:=w) (g:=f)
    (μ:=volume.restrict (Set.Ioc 0 R)) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hw) (by simpa only [ENNReal.ofReal_ofNat] using hf)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,w] using hh'

/-- Convergence in L² over a single period suffices to pass to each
    oscillatory response at a positive multiplier. -/
theorem response_L2_limit {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {g : ℕ → ℝ → ℂ} {h : ℝ → ℂ}
    (pg : ∀ n, Function.Periodic (g n) 1) (ph : Function.Periodic h 1)
    (hg : ∀ n, MemLp (g n) 2 (volume.restrict (Set.Ioc 0 1)))
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 1)))
    (hl : Tendsto (fun n => ∫ y in (0:ℝ)..1, ‖g n y - h y‖^2) atTop (𝓝 0))
    (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => response R f (g n) s x) atTop (𝓝 (response R f h s x)) := by
  have hd := mul_pos (exp_pos s) hx
  obtain ⟨N,hN⟩ := exists_nat_gt (exp s*x*R)
  let E := √(∫ y in Set.Ioc 0 R, ‖f y‖^2)
  have hlim : Tendsto (fun n => √((exp s*x)⁻¹ * ((N:ℝ) *
      ∫ y in (0:ℝ)..1, ‖g n y - h y‖^2)) * E) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,zero_mul] using
      (((hl.const_mul (N:ℝ)).const_mul (exp s*x)⁻¹).sqrt.mul_const E)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => norm_nonneg _) ?_
  intro n
  refine (response_distance (s:=s) (x:=x) hR hf (periodic_dilation_memLp (pg n) (hg n) hR hd)
    (periodic_dilation_memLp ph hh hR hd)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (periodic_dilation_bound ((pg n).sub ph)
    ((hg n).sub hh) hR hd hN.le)

end Irregular
