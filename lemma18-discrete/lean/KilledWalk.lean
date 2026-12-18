import WalkDrift
open Real MeasureTheory Finset
noncomputable section
namespace Lacunary

/-- A purely deterministic certificate for one interval. All stochastic
estimates are derived below from independent standardized increments. -/
structure ExitBounds (R : ℝ) (l n : ℕ) (b a : ℕ → ℝ) (v U G A D H δ r Q q : ℝ) : Prop where
  start : 0 < l
  order : l ≤ n
  vpos : 0 ≤ v
  upos : 1 ≤ U
  inc : R ≤ U
  gpos : 0 ≤ G
  apos : 0 ≤ A
  dpos : 0 ≤ D
  drift : driftBound U l ≤ δ
  error : 0 ≤ δ
  eps : 0 ≤ r
  small : r ≤ 1/6
  rare : 2*A ≤ 1/2
  positive : 0 ≤ Q
  cap : ∀ j ∈ Icc l n, v ≤ b j ∧ b j ≤ U ∧ ouPotential (b j) ≤ G
  height : ∀ j ∈ Ico l n, ∀ x, b (j+1) < x → x ≤ b j + 2*R*jump j →
    |a j*ouPotential x - 1| ≤ 3*r
  intensity : ∀ j ∈ Icc l n, 0 ≤ a j ∧ a j ≤ A
  variation : ∀ j ∈ Ico l n, |a (j+1)-a j| ≤ D*tick j
  elapsed : ∑ j ∈ Ico l n, tick j ≤ H
  quad : |(∑ j ∈ Ico l n, a j*tick j) - Q| ≤ q

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {R : ℝ} {l n : ℕ} {b a : ℕ → ℝ}
    {v U G A D H δ r Q q : ℝ}

def killedLoss (R v G A D δ H : ℝ) :=
  discreteLoss (tailCost R v) A (momentBound R v G) D δ H

private lemma tilt_sign {s r p : ℝ} (hs : |s| = 1) (hr : 0 ≤ r) (hr' : r ≤ 1/6)
    (hp : |p-1| ≤ 3*r) : s*((1-s*(6*r))*p-1) ≤ 0 := by
  have ht := abs_le.mp hp
  have h : 1/2 ≤ p := by linarith
  have hu : s*(p-1) ≤ 3*r := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs,one_mul]
    exact hp
  have hs' : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have he : s*((1-s*(6*r))*p-1) = s*(p-1)-6*r*p := by
    linear_combination -6*r*p*hs'
  rw [he]
  nlinarith

theorem tilted_survival (W : StandardWalk P Z R)
    (F : ExitBounds R l n b a v U G A D H δ r Q q)
    {s : ℝ} (hs : |s| = 1) :
    s*(massAt P Z b l n - ∏ j ∈ Ico l n, (1-(1-s*(6*r))*a j*tick j)) ≤
      killedLoss R v G A D δ H := by
  let k := 1-s*(6*r)
  have hab := abs_le.mp hs.le
  have hk : 0 ≤ k := by unfold k; nlinarith [F.small,F.eps]
  have hk' : k ≤ 2 := by unfold k; nlinarith [F.small,F.eps]
  have hB : 0 ≤ momentBound R v G := by
    have := F.vpos
    have := F.gpos
    unfold momentBound tailCost
    positivity
  refine le_trans ?_ (sum_loss (E := tailCost R v) (ε := fun j => driftBound U l * tick j)
    F.order F.apos hB F.dpos F.error hk hk' F.intensity F.variation
    (fun j _ => mul_le_mul_of_nonneg_right F.drift (by unfold tick; positivity)) F.elapsed)
  refine walk_product P Z b l ouPotential (fun i => k*a i) tick _ F.order hs hB W.meas
    (fun j => ouPotential_integrable P _ (walkState_measurable Z W.meas j)
      (walkState_bound P Z W.bound j))
    (W.initial b F.start F.vpos (F.cap l (mem_Icc.mpr ⟨le_rfl,F.order⟩)).1 hs)
    (exp_pos _).le (fun j hj => W.moment b F.start (mem_Icc.mp hj).1 F.vpos
      (F.cap j hj).1 (F.cap j hj).2.2)
    (fun j hj => mul_nonneg hk (F.intensity j hj).1) ?_ ?_ ?_
  · intro j hj
    have ha := F.intensity j (Ico_subset_Icc_self hj)
    have ht : tick j ≤ 1 := by unfold tick; rw [div_le_iff₀ (by positivity)]; simp
    exact ⟨by unfold tick; positivity, le_trans (mul_le_of_le_one_right
      (mul_nonneg hk ha.1) ht) ((mul_le_mul hk' ha.2 ha.1 (by norm_num)).trans
        (F.rare.trans (by norm_num)))⟩
  · exact fun j hj => W.drift b F.start (mem_Ico.mp hj).1 F.upos F.inc
      (F.cap j (Ico_subset_Icc_self hj)).2.1
  intro j hj
  filter_upwards [W.increment j] with ω h
  intro hω hx
  have hb := hω j (mem_Icc.mpr ⟨(mem_Ico.mp hj).1,le_rfl⟩)
  have hi := F.height j hj _ hx (by linarith [(abs_le.mp h).2])
  rw [mul_assoc k]
  exact tilt_sign hs F.eps F.small hi

theorem killed_walk_bounds (W : StandardWalk P Z R)
    (F : ExitBounds R l n b a v U G A D H δ r Q q) :
    exp (-(2*q + 6*r*Q) - 8*A*(Q+q)) - killedLoss R v G A D δ H * exp Q ≤
      massAt P Z b l n * exp Q ∧
    massAt P Z b l n * exp Q ≤ exp (2*q+6*r*Q) + killedLoss R v G A D δ H * exp Q := by
  have ha (j : ℕ) (hj : j ∈ Ico l n) : 0 ≤ a j*tick j ∧ a j*tick j ≤ A := by
    have hu := F.intensity j (Ico_subset_Icc_self hj)
    have ht : tick j ≤ 1 := by unfold tick; rw [div_le_iff₀ (by positivity)]; simp
    exact ⟨mul_nonneg hu.1 (by unfold tick; positivity),
      (mul_le_of_le_one_right hu.1 ht).trans hu.2⟩
  have he := F.eps
  have hl := (tilted_product (k := 1-(-1)*(6*r)) (r := 6*r)
    (by linarith) (by linarith [F.small]) (abs_le.mpr ⟨by linarith,by linarith⟩)
    ha F.apos F.rare F.positive F.quad).1
  have hu := (tilted_product (k := 1-1*(6*r)) (r := 6*r)
    (by linarith [F.small]) (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
    ha F.apos F.rare F.positive F.quad).2
  have lo := tilted_survival W F (s := -1) (by norm_num)
  have up := tilted_survival W F (s := 1) (by norm_num)
  have hlo := mul_le_mul_of_nonneg_right (show exp (-Q - (2*q+6*r*Q) - 8*A*(Q+q)) -
      killedLoss R v G A D δ H ≤ massAt P Z b l n by linarith only [hl,lo]) (exp_pos Q).le
  have hup := mul_le_mul_of_nonneg_right (show massAt P Z b l n ≤ exp (-Q+(2*q+6*r*Q)) +
      killedLoss R v G A D δ H by linarith only [hu,up]) (exp_pos Q).le
  rw [sub_mul,← exp_add,show -Q-(2*q+6*r*Q)-8*A*(Q+q)+Q =
    -(2*q+6*r*Q)-8*A*(Q+q) by ring] at hlo
  rw [add_mul,← exp_add,show -Q+(2*q+6*r*Q)+Q = 2*q+6*r*Q by ring] at hup
  exact ⟨hlo,hup⟩

end Lacunary
