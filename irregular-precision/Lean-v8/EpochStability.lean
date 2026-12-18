import ClockTest
import EpochSum

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular
variable {Ω : Type*} [MeasurableSpace Ω]

theorem epoch_summable_freshCrossing_iff (epoch : ℕ → ℕ) {L : ℕ}
    (hL : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ L)
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    {C : ℝ} (hC : 0 ≤ C) {z w : ℕ → Ω → ℝ}
    (hz : ∀ l, Measurable (z l)) (hw : ∀ l, Measurable (w l))
    {E : ℕ → Set Ω} (hE : ∀ l, MeasurableSet (E l))
    (he : Summable fun l => (μ l).real (E l))
    (h : ∀ᶠ l in atTop, ∀ x ∉ E l, |z l x - w l x| ≤ C / √(log (epoch l:ℝ))) :
    (Summable fun l => freshCrossing (μ l) (z l)) ↔
      Summable fun l => freshCrossing (μ l) (w l) := by
  have hi' : Summable fun l : ℕ => 1/(l:ℝ)^2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hi : Summable fun l : ℕ => 1/(epoch l:ℝ)^2 :=
    summable_of_epoch_bound hL (fun _ => by positivity) hi' (fun _ => by positivity) (fun _ => le_rfl)
  have hepoch := tendsto_epoch_atTop hL
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually
      (((hs.mul_left (exp (C^2/2 + 2*C))).add hi).add he) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h, hepoch.eventually (ht.eventually (eventually_ge_atTop 1)),
      hepoch.eventually (eventually_gt_atTop 0)] with l H hl hp
    rw [Real.norm_of_nonneg (show 0 ≤ freshCrossing (μ l) (w l) from measureReal_nonneg)]
    exact freshCrossing_log_shift (μ l) hl (by exact_mod_cast hp) hC (hz l) (hw l) (hE l)
      fun x hx => (abs_sub_le_iff.mp (H x hx)).1
  · intro hs
    refine Summable.of_norm_bounded_eventually
      (((hs.mul_left (exp (C^2/2 + 2*C))).add hi).add he) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h, hepoch.eventually (ht.eventually (eventually_ge_atTop 1)),
      hepoch.eventually (eventually_gt_atTop 0)] with l H hl hp
    rw [Real.norm_of_nonneg (show 0 ≤ freshCrossing (μ l) (z l) from measureReal_nonneg)]
    exact freshCrossing_log_shift (μ l) hl (by exact_mod_cast hp) hC (hw l) (hz l) (hE l)
      fun x hx => (abs_sub_le_iff.mp (H x hx)).2

theorem epoch_score_series_stability (epoch : ℕ → ℕ) {L : ℕ}
    (hL : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ L)
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (T : ℕ → Test) (X Y : ℕ → Ω → Trace) (σ : ℕ → ℝ)
    (hσ : ∀ l, 0 < σ l) (hd : ∀ l, separated (T l))
    (hx : ∀ l, Measurable fun x => value (T l) (X l x))
    (hy : ∀ l, Measurable fun x => value (T l) (Y l x))
    {E : ℕ → Set Ω} (hE : ∀ l, MeasurableSet (E l))
    (he : Summable fun l => (μ l).real (E l))
    {C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ᶠ l in atTop, ∀ x ∉ E l, Near (T l) (X l x) (Y l x)
      ((C / √(log (epoch l:ℝ))) * σ l)) :
    (Summable fun l => scoreProb (μ l) (T l) (X l) (σ l)) ↔
      Summable fun l => scoreProb (μ l) (T l) (Y l) (σ l) := by
  have hp (U : ℕ → Ω → Trace) :
      (fun l => scoreProb (μ l) (T l) (U l) (σ l)) =
      (fun l => freshCrossing (μ l) (fun x => -value (T l) (U l x) / σ l)) :=
    funext fun l => scoreProb_eq _ _ _ (hσ l) (hd l)
  rw [hp X, hp Y]
  apply epoch_summable_freshCrossing_iff epoch hL μ hC
    (fun l => (hx l).neg.div_const _) (fun l => (hy l).neg.div_const _) hE he
  filter_upwards [hn] with l hl
  intro x h
  simp only [Pi.neg_apply]
  rw [← sub_div, neg_sub_neg, abs_div, abs_of_pos (hσ l), div_le_iff₀ (hσ l), abs_sub_comm]
  exact near_value (hl x h)

theorem epoch_clock_series_comparison (epoch : ℕ → ℕ) {L : ℕ}
    (hL : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ L)
    (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    (P : ℕ → Calendar) (N M : ℕ → ℕ) {I a : ℝ} (hi : 0 ≤ I) (ha : 0 ≤ a)
    (B S : ℕ → Ω → ℕ → ℝ) (σ b V : ℕ → ℝ) (v : ℕ → ℕ → NNReal)
    (hd : ∀ l, separated (P l).test)
    (hσ : ∀ l, 0 < σ l) (hb : ∀ l, 0 < b l) (hV : ∀ l, 0 < V l)
    (hB : ∀ l t, Measurable fun ω => B l ω t)
    (hS : ∀ l t, Measurable fun ω => S l ω t)
    (hv : ∀ l, ∀ t ∈ dates (P l), (v l t : ℝ) ≤ V l)
    (hlaw : ∀ l, ∀ t ∈ dates (P l),
        HasLaw (fun ω => B l ω (N t) - B l ω (M t))
          (gaussianReal 0 (v l t)) (μ l))
    (hsum : Summable fun l => ((dates (P l)).card : ℝ) * 2 *
       exp (-((b l)^2)/(2*V l)))
    {C : ℝ} (hC : 0 ≤ C)
    (hcost : ∀ᶠ l in atTop,
        charge (P l) (deviation N M I a (b l)) ≤ C / √(log (epoch l:ℝ)) * σ l) :
    (Summable fun l => clockProb (μ l) (P l) N I a (σ l) (B l) (S l)) ↔
     Summable fun l => clockProb (μ l) (P l) M I a (σ l) (B l) (S l) := by
  let E := fun l => badDates (P l) N M (B l) (b l)
  have he : Summable fun l => (μ l).real (E l) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ hsum
    intro l
    exact gaussian_max_increment (μ l) (dates (P l))
      (fun t ω => B l ω (N t) - B l ω (M t)) (v l) (hb l) (hV l) (hv l) (hlaw l)
  apply epoch_score_series_stability epoch hL μ (fun l => (P l).test)
    (fun l ω => clockTrace (P l) N I a (B l ω) (S l ω))
    (fun l ω => clockTrace (P l) M I a (B l ω) (S l ω)) σ hσ hd
    (fun l => measurable_clock_value _ _ _ _ _ _ (hB l) (hS l))
    (fun l => measurable_clock_value _ _ _ _ _ _ (hB l) (hS l))
    (fun l => measurable_badDates _ _ _ _ _ (hB l)) he hC
  filter_upwards [hcost] with l h
  intro ω hw
  exact clock_near _ _ _ hi ha _ _ (fun t ht => le_of_not_gt fun h' =>
    hw ⟨t,ht,h'⟩) h

end Irregular
