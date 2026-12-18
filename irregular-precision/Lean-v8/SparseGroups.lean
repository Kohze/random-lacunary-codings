import Mathlib.Analysis.PSeries

open Filter Finset Real
open scoped Classical
noncomputable section
namespace Irregular

/-- Sparse, chronologically ordered groups for a prescribed diverging allowance.
    The allowance need not be increasing. -/
structure HarmonicGroups (A : ℕ → ℝ) where
  group : ℕ → Finset ℕ
  consecutive : ∀ l, ∃ a b : ℕ, a < b ∧ group l = Ico a b
  ordered : ∀ l k, l < k → ∀ i ∈ group l, ∀ j ∈ group k, i < j
  low : ∀ l, 1 ≤ ∑ i ∈ group l, 1/(i:ℝ)
  high : ∀ l, (∑ i ∈ group l, 1/(i:ℝ)) ≤ 2
  logsize : ∀ l, ∀ i ∈ group l, max 2 ((2:ℝ)^l) ≤ log (i:ℝ)
  budget : ∀ l, ∀ i ∈ group l, ∀ t : ℕ, 2^(i-1) ≤ t → (l:ℝ)+1 ≤ A t

/-- Stop at the first endpoint with harmonic mass at least one.
    Its last summand contributes at most one. -/
theorem harmonic_group_endpoint (a : ℕ) (ha : 1 ≤ a) :
    ∃ b : ℕ, a < b ∧ 1 ≤ (∑ i ∈ Ico a b, 1/(i:ℝ)) ∧
      (∑ i ∈ Ico a b, 1/(i:ℝ)) ≤ 2 := by
  have ht : Tendsto (fun b => ∑ i ∈ range b, 1/(i:ℝ)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => by positivity)).mp
      Real.not_summable_one_div_natCast
  have hex : ∃ b : ℕ, 1 ≤ ∑ i ∈ Ico a b, 1/(i:ℝ) := by
    obtain ⟨b,hab,hb⟩ := ((eventually_ge_atTop a).and
      (ht.eventually (eventually_ge_atTop (1 + ∑ i ∈ range a, 1/(i:ℝ))))).exists
    refine ⟨b, ?_⟩
    rw [sum_Ico_eq_sub _ hab]
    exact le_sub_iff_add_le.mpr hb
  have hl := Nat.find_spec hex
  have hlt : a < Nat.find hex := by
    by_contra! hh
    rw [Ico_eq_empty_of_le hh, sum_empty] at hl
    norm_num at hl
  refine ⟨Nat.find hex, hlt, hl, ?_⟩
  let c := Nat.find hex - 1
  have hac : a ≤ c := by unfold c; omega
  have he : Nat.find hex = c+1 := by unfold c; omega
  have hpre : (∑ i ∈ Ico a c, 1/(i:ℝ)) < 1 :=
    lt_of_not_ge (Nat.find_min hex (by omega : c < Nat.find hex))
  have hc : (1:ℝ) ≤ c := by exact_mod_cast ha.trans hac
  have hlast : 1/(c:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < c)).mpr (by linarith)
  rw [he, sum_Ico_succ_top hac]
  linarith

variable {A : ℕ → ℝ}

theorem harmonic_groups_exist (hA : Tendsto A atTop atTop) : Nonempty (HarmonicGroups A) := by
  have hlog : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun i : ℕ => (2:ℕ)^(i-1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp (tendsto_sub_atTop_nat 1)
  have hcut (l : ℕ) : ∃ d : ℕ, ∀ i : ℕ, d ≤ i →
      max 2 ((2:ℝ)^l) ≤ log (i:ℝ) ∧ ∀ t : ℕ, 2^(i-1) ≤ t → (l:ℝ)+1 ≤ A t := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (hA.eventually (eventually_ge_atTop ((l:ℝ)+1)))
    apply eventually_atTop.mp
    filter_upwards [hlog.eventually (eventually_ge_atTop (max 2 ((2:ℝ)^l))),
      hpow.eventually (eventually_ge_atTop m)] with i hi hmi
    exact ⟨hi, fun t ht => hm t (hmi.trans ht)⟩
  choose d hd using hcut
  have hnext (l m : ℕ) := harmonic_group_endpoint (max (d l) (m+1)) (by omega)
  choose stop hstop using hnext
  let b := Nat.rec (motive := fun _ => ℕ) 0 stop
  let a := fun l => max (d l) (b l + 1)
  have hb (l : ℕ) : a l < b (l+1) ∧ 1 ≤ (∑ i ∈ Ico (a l) (b (l+1)), 1/(i:ℝ)) ∧
      (∑ i ∈ Ico (a l) (b (l+1)), 1/(i:ℝ)) ≤ 2 := hstop l (b l)
  have ha (l : ℕ) : b l < a l := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hm : StrictMono b := strictMono_nat_of_lt_succ fun l => (ha l).trans (hb l).1
  have hc (l i : ℕ) (hi : i ∈ Ico (a l) (b (l+1))) :=
    hd l i ((le_max_left _ _).trans (mem_Ico.mp hi).1)
  refine ⟨⟨fun l => Ico (a l) (b (l+1)), fun l => ⟨a l, b (l+1), (hb l).1, rfl⟩,
    ?_, fun l => (hb l).2.1, fun l => (hb l).2.2,
    fun l i hi => (hc l i hi).1, fun l i hi => (hc l i hi).2⟩⟩
  intro l k hlk i hi j hj
  exact (mem_Ico.mp hi).2.trans_le ((hm.monotone (Nat.succ_le_of_lt hlk)).trans
    ((ha k).le.trans (mem_Ico.mp hj).1))

variable (q : HarmonicGroups A)

theorem HarmonicGroups.mem_unique {i l k : ℕ} (hi : i ∈ q.group l) (hj : i ∈ q.group k) :
    l = k := by
  rcases lt_trichotomy l k with h|h|h
  · exact (lt_irrefl i (q.ordered l k h i hi i hj)).elim
  · exact h
  · exact (lt_irrefl i (q.ordered k l h i hj i hi)).elim

theorem HarmonicGroups.disjoint {l k : ℕ} (h : l ≠ k) : Disjoint (q.group l) (q.group k) :=
  Finset.disjoint_left.mpr fun _ hi hj => h (q.mem_unique hi hj)

theorem HarmonicGroups.nonempty (l : ℕ) : (q.group l).Nonempty := by
  obtain ⟨a,b,hab,he⟩ := q.consecutive l
  rw [he]
  exact ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩

/-- Zero denotes an unmodified block. The group indexed by l has level l+1. -/
def HarmonicGroups.level (i : ℕ) : ℕ :=
  if h : ∃ l, i ∈ q.group l then Nat.find h + 1 else 0

theorem HarmonicGroups.level_of_mem {i l : ℕ} (hi : i ∈ q.group l) : q.level i = l+1 := by
  have h : ∃ k, i ∈ q.group k := ⟨l,hi⟩
  rw [HarmonicGroups.level, dite_eq_left h, q.mem_unique (Nat.find_spec h) hi]

theorem HarmonicGroups.level_eq_succ_iff (i l : ℕ) :
    q.level i = l+1 ↔ i ∈ q.group l := by
  refine ⟨fun h => ?_, fun hi => q.level_of_mem hi⟩
  by_cases he : ∃ k, i ∈ q.group k
  · obtain ⟨k,hk⟩ := he
    have hkl := Nat.succ.inj ((q.level_of_mem hk).symm.trans h)
    rwa [← hkl]
  · rw [HarmonicGroups.level, dite_eq_right he] at h
    omega

theorem HarmonicGroups.level_eq_zero_iff (i : ℕ) :
    q.level i = 0 ↔ ∀ l, i ∉ q.group l := by
  constructor
  · intro hi l hl
    rw [q.level_of_mem hl] at hi
    omega
  · intro h
    exact dite_eq_right (show ¬ ∃ l, i ∈ q.group l from not_exists.mpr h)

theorem HarmonicGroups.level_le_of_mem {i j l : ℕ} (hi : i ∈ q.group l) (hj : j ≤ i) :
    q.level j ≤ l+1 := by
  by_cases h : ∃ k, j ∈ q.group k
  · obtain ⟨k,hk⟩ := h
    rw [q.level_of_mem hk]
    exact Nat.succ_le_succ (le_of_not_gt fun hlt => hj.not_gt (q.ordered l k hlt i hi j hk))
  · rw [(q.level_eq_zero_iff j).2 (not_exists.mp h)]
    exact Nat.zero_le _

theorem HarmonicGroups.level_budget {i t : ℕ} (hi : q.level i ≠ 0) (ht : 2^(i-1) ≤ t) :
    (q.level i : ℝ) ≤ A t := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h := q.budget l i ((q.level_eq_succ_iff i l).mp hl) t ht
  rwa [hl, Nat.cast_succ]

theorem HarmonicGroups.level_logsize {i : ℕ} (hi : q.level i ≠ 0) :
    max 2 ((2:ℝ)^(q.level i - 1)) ≤ log (i:ℝ) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h := q.logsize l i ((q.level_eq_succ_iff i l).mp hl)
  simpa only [hl, Nat.succ_sub_one] using h

end Irregular
