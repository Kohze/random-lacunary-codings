import DirectResponse
open MeasureTheory Finset Real
noncomputable section
namespace Irregular

def spread (K f : ℝ → ℝ) (z : ℝ) := ∫ u, K (z-u) * f u
def spreadChange (K f L : ℝ → ℝ) (z : ℝ) := ∫ u, (K (z-u)*f u) * (L u-1)

theorem spread_int {K f : ℝ → ℝ} (z : ℝ)
    (hk : Measurable K) (hk₂ : Integrable (fun u => K u ^ 2))
    (hf : Measurable f) (hf₂ : Integrable (fun u => f u ^ 2)) :
    Integrable (fun u => K (z-u)*f u) := by
  have hm : Measurable (fun u => K (z-u)) := hk.comp (measurable_const.sub measurable_id)
  have h₂ : MemLp (fun u => K (z-u)) 2 volume :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      ((volume.measurePreserving_sub_left z).integrable_comp_of_integrable hk₂)
  exact h₂.integrable_mul ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf₂)

theorem spread_change_int {K f L : ℝ → ℝ} {D : ℝ} {z : ℝ}
    (hi : Integrable (fun u => K (z-u)*f u)) (hl : Measurable L)
    (hb : ∀ u, 0 ≤ L u ∧ L u ≤ D) :
    Integrable (fun u => (K (z-u)*f u)*(L u-1)) := by
  apply (hi.norm.mul_const (D+1)).mono' (hi.1.mul (hl.sub measurable_const).aestronglyMeasurable)
  filter_upwards with u
  change ‖(K (z-u)*f u)*(L u-1)‖ ≤ ‖K (z-u)*f u‖ * (D+1)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(hb u).1,(hb u).2]

theorem spread_telescoping {s n : ℕ} (hsn : s ≤ n)
    (K : ℝ → ℝ) (H L : ℕ → ℝ → ℝ) (Y : ℝ → ℝ) (z : ℝ)
    (hp : ∀ y, 0 ≤ K y)
    (hi : ∀ j ∈ Icc s n, Integrable (fun u => K (z-u)*H j u))
    (hz : ∀ j ∈ Ico s n, Integrable (fun u => (K (z-u)*H j u)*(L (j+1) u-1)))
    (hy : Integrable (fun u => K (z-u)*Y u))
    (hY : ∀ u, 0 ≤ Y u ∧ Y u ≤ H n u)
    (hup : ∀ j ∈ Ico s n, ∀ u, H (j+1) u ≤ H j u * L (j+1) u) :
    0 ≤ spread K Y z ∧ spread K Y z ≤ spread K (H s) z +
      ∑ j ∈ Ico s n, |spreadChange K (H j) (L (j+1)) z| := by
  refine ⟨integral_nonneg fun u => mul_nonneg (hp _) (hY u).1,?_⟩
  apply (integral_mono hy (hi n (mem_Icc.mpr ⟨hsn,le_rfl⟩))
    (fun u => mul_le_mul_of_nonneg_left (hY u).2 (hp _))).trans
  have hb (k : ℕ) (hsk : s ≤ k) (hkn : k ≤ n) :
      spread K (H k) z ≤ spread K (H s) z +
        ∑ j ∈ Ico s k, |spreadChange K (H j) (L (j+1)) z| := by
    induction k, hsk using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hh := mem_Ico.mpr (show s ≤ j ∧ j < n from ⟨hj,hkn⟩)
      have ha := hi j (mem_Icc.mpr ⟨hj,by omega⟩)
      have h₁ : spread K (H (j+1)) z ≤ spread K (H j) z + spreadChange K (H j) (L (j+1)) z := by
        unfold spread spreadChange
        rw [← integral_add ha (hz j hh)]
        apply integral_mono (hi _ (mem_Icc.mpr ⟨by omega,hkn⟩)) (ha.add (hz j hh))
        intro u
        simp only [Pi.add_apply]
        linarith only [mul_le_mul_of_nonneg_left (hup j hh u) (hp (z-u))]
      rw [sum_Ico_succ_top hj,← add_assoc]
      exact h₁.trans (add_le_add (ih (by omega)) (le_abs_self _))
  exact hb n hsn le_rfl

end Irregular
