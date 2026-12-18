import CouplingApplication
import TailLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Irregular.Recovery

variable {Ω D U : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace U]
    [Nonempty Ω] [StandardBorelSpace Ω] [StandardBorelSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A full set need not be Borel. All pairs on it with equal observations
    must agree on the decoded event. -/
theorem decode_event {f : Ω → D} (hf : Measurable f) {P : Ω → Prop} (hp : ∀ᵐ x ∂μ, P x)
    {E : Set Ω} (he : MeasurableSet E)
    (h : ∀ x y, P x → P y → f x = f y → (x ∈ E ↔ y ∈ E)) :
    ∃ T : Set D, MeasurableSet T ∧ E =ᵐ[μ] f ⁻¹' T := by
  let ν := μ.map f
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨K,hK,hmap,hf',ha⟩ := SequenceLaw.fiber_full
    (show MeasurePreserving f μ ν from ⟨hf,rfl⟩) measurable_id
  let T := {d | 0 < K d E}
  have hm : MeasurableSet T := measurableSet_lt measurable_const (Kernel.measurable_coe K he)
  have hh : ∀ᵐ z ∂ν ⊗ₘ K, z.2 ∈ E ↔ z.1 ∈ T := by
    apply Measure.ae_compProd_of_ae_ae ((he.preimage measurable_snd).iff (hm.preimage measurable_fst))
    filter_upwards [hf',ha P hp] with d hd hP
    filter_upwards [hd,hP] with x hx hpx
    have hc : ∀ᵐ y ∂K d, x ∈ E ↔ y ∈ E := by
      filter_upwards [hd,hP] with y hy hpy
      exact h x y hpx hpy (hx.trans hy.symm)
    change x ∈ E ↔ 0 < K d E
    constructor
    · intro hx'
      by_contra! hn
      have hn' : ∀ᵐ y ∂K d, y ∉ E := by
        rw [ae_iff]
        simpa using (le_antisymm hn zero_le)
      obtain ⟨y,hy,hny⟩ := (hc.and hn').exists
      exact hny (hy.mp hx')
    · intro hpos
      by_contra hn
      have hn' : ∀ᵐ y ∂K d, y ∉ E := hc.mono fun _ he' hh' => hn (he'.mpr hh')
      exact hpos.ne' (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hn')
  rw [Kernel.map_id] at hmap
  rw [hmap] at hh
  refine ⟨T,hm,?_⟩
  filter_upwards [ae_of_ae_map (hf.prodMk measurable_id).aemeasurable hh] with x hx
  exact propext hx

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Irregular.Recovery

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Nonempty Ω] [StandardBorelSpace Ω] [StandardBorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Representatives for each deletion determine one event in the
    completed output tail, with the prescribed pullback. -/
theorem recover_tail {Y : Ω → ℕ → A} (hy : Measurable Y)
    {Z : Ω → ℝ} (hz : Measurable Z)
    (h : ∀ n : ℕ, ∃ P : Ω → Prop, (∀ᵐ x ∂μ, P x) ∧
      ∀ x y, P x → P y → dropLetters n (Y x) = dropLetters n (Y y) → Z x = Z y)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∃ T : Set (ℕ → A), MeasurableSet T ∧ InCompletedTail (μ.map Y) T ∧
      Z ⁻¹' s =ᵐ[μ] Y ⁻¹' T := by
  have hm (n : ℕ) : Measurable (dropLetters (A:=A) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (n+i)
  have hd (n : ℕ) : ∃ D : Set (ℕ → A), MeasurableSet D ∧
      Z ⁻¹' s =ᵐ[μ] Y ⁻¹' (dropLetters n ⁻¹' D) := by
    obtain ⟨P,hp,he⟩ := h n
    refine decode_event μ ((hm n).comp hy) hp (hs.preimage hz) ?_
    intro x y hx hy' hxy
    exact iff_of_eq (congrArg (· ∈ s) (he x y hx hy' hxy))
  choose D hD he using hd
  let T := dropLetters 0 ⁻¹' D 0
  have hT : MeasurableSet T := (hD 0).preimage (hm 0)
  refine ⟨T,hT,?_,he 0⟩
  intro n
  refine ⟨D n,hD n,?_⟩
  have eq : ∀ᵐ y ∂μ.map Y, y ∈ T ↔ y ∈ dropLetters n ⁻¹' D n := by
    refine (ae_map_iff hy.aemeasurable (hT.iff ((hD n).preimage (hm n)))).mpr ?_
    filter_upwards [(he 0).symm.trans (he n)] with x hx
    exact iff_of_eq hx
  exact eq.mono fun _ hx => propext hx

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped Topology Classical
noncomputable section
namespace Irregular.Recovery
open SequenceLaw FilterChain RowModel Rows Observer

theorem decode_close {B : Budget} (hb : 0 < B.P) (r : Resets) (O : Set ℕ)
    {D : ℕ → ℝ} {d : ℝ} (hd : Tendsto D atTop (𝓝 d)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ e L, ∀ j ∈ used r O m n e L,
      |decode B n r O m (encode B n e L D) j-d| < ε := by
  have ht := (tendsto_rpow_neg_atTop hb).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hu := Metric.tendsto_nhds.mp hd (ε/2) (half_pos he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop M] with m hm
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with n hn e L j hj
  obtain ⟨a,ha,h⟩ := decode_spec B n r O m e L D j hj
  have hja : j ≤ a.2.1 := by
    rcases ha with ⟨rfl,hh⟩|⟨_,hh⟩
    · exact (dates_valid hh).2.2.2.1
    exact (dates_valid hh).2.2.2.1
  have h₁ := hM a.2.1 (hm.trans ((used_valid hj).1.trans hja))
  rw [Real.dist_eq] at h₁
  have h₂ : Observer.width B.P (2^n) a.2.2 < ε/2 := by
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity : 0 ≤ ((2:ℝ)^n)^(-B.P))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))) hn
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (D a.2.1) _).trans_lt ((add_lt_add (h.trans_lt h₂) h₁).trans_eq
    (add_halves ε))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}

theorem near_win (fit : Fits r B b R z p D a) (O : Set ℕ) (m : ℕ) (hm : m ≤ r.s a)
    (u : Eligible r) {d ε : ℝ} (hd : ∀ e L, ∀ j ∈ used r O m u.val.1 e L,
      |decode B u.val.1 r O m (encode B u.val.1 e L D) j-d| < ε)
    (hH : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (ha : a ≤ u.val.2)
    (ht : trimmedTicket r O (maskedSum b.actual O z) (fun j => (p j:ℝ)) (r.s a) u) :
    ∃ c ∈ candidates (grid r B) u.val.1,
      (∀ j ∈ selected r O m u.val.1 c, |decode B u.val.1 r O m c j-d| < ε) ∧
      (∀ j ∈ selected r O m u.val.1 c,
        b.row (predict r B O m R u.val.1 c j) = b.row (productPhase z.1.1 z.1.2 j)) ∧
      testPenalty (grid r B) u.val.1 c ≤ ∑ j ∈ selected r O m u.val.1 c, b.actual j z := by
  obtain ⟨K,v,t,hK,hv,ht',h⟩ := ht
  obtain ⟨ht₁,_,ht₂,_⟩ := mem_filter.mp ht'
  rw [pow_succ,mul_comm] at ht₂
  have hs := (mem_Icc.mp ht₁).1
  have hv' : ∀ k ∈ K, v k ∈ (blockWindow r k).times ∧ r.s a ≤ r.s k :=
    fun k hk => ⟨(hv k hk).1,(hv k hk).2.1⟩
  have hc := in_codes r B u.val.1 u.val.2 t K v p hH hJ hs ht₂.le hK
    (fun k hk => (hv k hk).1) (fit.height _)
  refine ⟨_,encode_mem B u.val.1 r _ _ D hc (fit.terminal _ _ ht₂.le) ?_,
    hd _ _,match_rows fit O m _ _ _ K v ha ht₁ ht₂.le hK hv',
    Observer.charge r B b.actual O z m a hm p u ha K v t hK hv' h D⟩
  intro w hw
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_toList.mp hw)
  exact fit.earlier _ _ _ _ _ hs ht₂.le (mem_range.mp (mem_filter.mp (hK hk)).1)
    (hv' k hk).2 (hv' k hk).1

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}


/-- A score test may impose local typicality checks using only scores
    on the selected dates. A separated candidate must pass those too. -/
abbrev Check := ℕ → Finset ℕ → (ℕ → ℝ) → Prop

def scores (b : Rows I A) (z : Physical A) (s : Finset ℕ) (X : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ∈ s then log (b.ratio (X j) (z.2 j)) else 0

def passes (b : Rows I A) (z : Physical A) (test : Check) :=
  ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, (∀ j ∈ s, m ≤ j) →
    test m s (scores b z s (productPhase z.1.1 z.1.2))

def hits (b : Rows I A) (r : Resets) (B : Budget) (O : Set ℕ)
    (z : Physical A) (test : Check) (d ε : ℝ) (m n : ℕ) :=
  ∃ c ∈ candidates (grid r B) n,
    let s := selected r O m n c
    let X := predict r B O m (total z.1.1) n c
    (∀ j ∈ s, |decode B n r O m c j-d| < ε) ∧
    (∀ j ∈ s, 0 < b.ratio (X j) (z.2 j)) ∧
    test m s (scores b z s X) ∧
    testPenalty (grid r B) n c ≤ ∑ j ∈ s, scores b z s X j

theorem score_match {z' : Physical A} {s : Finset ℕ} {X : ℕ → ℝ} {O : Set ℕ}
    {test : Check} {m : ℕ} (hd : ∀ j ∈ s, m ≤ j ∧ j ∈ O)
    (hy : ∀ j ≥ m, z.2 j = z'.2 j)
    (hp : ∀ j, 0 < b.factor O z'.1 j (z'.2 j))
    (ht : test m s (scores b z' s (productPhase z'.1.1 z'.1.2)))
    (hx : ∀ j ∈ s, b.row (X j) = b.row (productPhase z'.1.1 z'.1.2 j)) :
    (∀ j ∈ s, 0 < b.ratio (X j) (z.2 j)) ∧ test m s (scores b z s X) ∧
      ∑ j ∈ s, b.actual j z' = ∑ j ∈ s, scores b z s X j := by
  have he (j : ℕ) (hj : j ∈ s) :
      b.ratio (X j) (z.2 j) = b.ratio (productPhase z'.1.1 z'.1.2 j) (z'.2 j) := by
    rw [ratio,ratio,hx j hj,hy j (hd j hj).1]
  have hs : scores b z s X = scores b z' s (productPhase z'.1.1 z'.1.2) := by
    funext j
    by_cases hj : j ∈ s
    · simp only [scores,ite_eq_left hj,he j hj]
    simp only [scores,ite_eq_right hj]
  refine ⟨?_,hs.symm ▸ ht,?_⟩
  · intro j hj
    rw [he j hj]
    simpa only [Rows.factor,Rows.step,ite_eq_left (hd j hj).2] using hp j
  rw [hs]
  exact sum_congr rfl fun j hj => by rw [scores,ite_eq_left hj]; rfl

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}


theorem rival_hits {z' : Physical A} (O : Set ℕ) (test : Check)
    (hP : 0 < B.P) (hH : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (fit : ∀ᶠ a : ℕ in atTop, Fits r B b (total z.1.1) z' p D a)
    (hc : ∃ c : ℝ, 0 ≤ c ∧ ∀ t, (p t:ℝ) ≤ maskedSum multiplier Set.univ z' t+c)
    (hp : ∀ j, 0 < b.factor O z'.1 j (z'.2 j))
    (hw : b.crossings O r z') (ht : passes b z' test)
    (hy : ∀ᶠ j : ℕ in atTop, z.2 j = z'.2 j)
    {d ε : ℝ} (hd : Tendsto D atTop (𝓝 d)) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ᶠ n : ℕ in atTop, hits b r B O z test d ε m n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hy
  filter_upwards [eventually_ge_atTop N,ht,decode_close hP r O hd he] with m hm ht' hdec
  obtain ⟨a,ha,hfit⟩ := ((eventually_ge_atTop m).and fit).exists
  have hcross := hw (fun j => (p j:ℝ)) hc a
  have hl := (eligible_block_tendsto r).eventually (eventually_ge_atTop a)
  intro hfail
  apply hcross
  filter_upwards [hl,(eligible_epoch_tendsto r).eventually (hdec.and hfail)] with u hu hu' h
  obtain ⟨c,hc',hd',hx,hscore⟩ := near_win hfit O m (ha.trans (r.mono.id_le _))
    u hu'.1 hH hJ hu h
  apply hu'.2
  obtain ⟨hp',ht'',heq⟩ := score_match (z:=z) (z':=z') (s:=selected r O m u.val.1 c)
    (fun _ hj => used_valid hj) (fun j hj => hN j (hm.trans hj)) hp
    (ht' _ (fun _ hj => (used_valid hj).1)) hx
  exact ⟨c,hc',hd',hp',ht'',hscore.trans heq.le⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {r : Resets} {B : Budget} {b : Rows I A} {R : ℕ → ℝ}
    {z : Physical A} {p : ℕ → ℕ} {D : ℕ → ℝ} {a : ℕ}


def excludes (b : Rows I A) (r : Resets) (B : Budget) (O : Set ℕ)
    (z : Physical A) (test : Check) :=
  ∀ d : ℝ, d ≠ z.1.2 → ∃ ε : ℝ, 0 < ε ∧
    ∃ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ¬ hits b r B O z test d ε m n

def corrected (z : Physical A) (c : ℕ → ℝ) (v : ℝ) :=
  Tendsto (fun j => z.1.2 + total z.1.1 j - c j) atTop (𝓝 v)

theorem agree {z' : Physical A} (O : Set ℕ) (test : Check) {c : ℕ → ℝ} {v v' : ℝ}
    (h : corrected z c v) (h' : corrected z' c v')
    (hP : 0 < B.P) (hH : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (fit : ∀ᶠ a : ℕ in atTop, Fits r B b (total z.1.1) z' p
      (Observer.residual z'.1.1 z.1.1 z'.1.2) a)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, (p t:ℝ) ≤ maskedSum multiplier Set.univ z' t+C)
    (hp : ∀ j, 0 < b.factor O z'.1 j (z'.2 j))
    (hw : b.crossings O r z') (ht : passes b z' test)
    (hy : ∀ᶠ j : ℕ in atTop, z.2 j = z'.2 j) (hx : excludes b r B O z test) :
    v = v' := by
  have hd : Tendsto (Observer.residual z'.1.1 z.1.1 z'.1.2) atTop (𝓝 (v'-v+z.1.2)) := by
    unfold corrected at h h'
    refine ((h'.sub h).add_const z.1.2).congr ?_
    intro j
    unfold Observer.residual
    ring
  by_contra hne
  obtain ⟨ε,he,hm⟩ := hx (v'-v+z.1.2) (by intro heq; apply hne; linarith)
  have hh := rival_hits O test hP hH hJ fit hc hp hw ht hy hd he
  exact hm (hh.mono fun _ hh' hfail => hh' hfail)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {A I : Type*} [MeasurableSpace A] [Fintype I] [StandardBorelSpace A] [Nonempty A]
    {r : Resets} {B : Budget} {b : Rows I A} {O : Set ℕ}
    {H W χ ε K γ Γ L : ℝ}

theorem recovery_criterion (μ : Measure (Physical A)) [IsProbabilityMeasure μ] (test : Check)
    (hh : 0 ≤ H) (hk : 0 < K) (he : 0 < ε) (hg : 0 ≤ γ) (hg' : γ+3*ε ≤ χ)
    (hf : χ+3*ε ≤ Γ) (hl : 0 < L) (hr : ∀ j : ℕ, r.g j ≤ γ*j)
    (hP : B.P = 2*K+10) (hH : 2*H ≤ (B.H:ℝ)) (hB : 2 ≤ B.H) (hJ : 4/r.δ ≤ (B.J:ℝ))
    (hC : W+4*H ≤ B.C) (hC' : price Γ L ≤ B.C)
    (S : Set Scales) (hs : ∀ x ∈ S, ∀ y ∈ S, Observer.close r Γ L x y)
    (c : ℕ → ℝ) (Z : Physical A → ℝ) (hz : Measurable Z)
    (ha : ∀ᵐ z ∂μ, z.1.1 ∈ S ∧ goodPath H z.1.1 ∧ |z.1.2| ≤ W ∧
      regular (total z.1.1) χ ε K ∧ protectedRows b z.1.1 z.1.2 ∧
      (∀ j, 0 < b.factor O z.1 j (z.2 j)) ∧ b.crossings O r z ∧ corrected z c (Z z))
    (ht : ∀ᵐ z ∂μ, passes b z test)
    (hx : ∀ᵐ z ∂μ, excludes b r B O z test)
    {s : Set ℝ} (hs' : MeasurableSet s) :
    ∃ T : Set (Letters A), MeasurableSet T ∧ InCompletedTail (μ.map Prod.snd) T ∧
      Z ⁻¹' s =ᵐ[μ] Prod.snd ⁻¹' T := by
  refine recover_tail μ measurable_snd hz ?_ hs'
  intro n
  refine ⟨_,ha.and (ht.and hx),?_⟩
  rintro z z' ⟨⟨hz₁,hz₂,_,_,_,_,_,hv⟩,_,hex⟩
    ⟨⟨hy₁,hy₂,hy₃,hreg,hpr,hpos,hw,hv'⟩,ht',_⟩ hdrop
  have hcl := hs _ hy₁ _ hz₁
  have hst := stabilized hy₂ hreg hk he (by linarith) hf hcl hl hpr
  have hoff := offset_bound hreg hk he hg' hf hcl hl hg hr B hC' z'.1.2
  refine agree (p:=levels z'.1.1) O test hv hv' (by rw [hP]; positivity) hB hJ
    ?_ ?_ hpos hw ht' ?_ hex
  · filter_upwards [hst,hoff] with a h₁ h₂
    refine ⟨slab_height hy₂ hh hH,residual_bound hy₂ hz₂ hh hy₃ hC,h₂,?_⟩
    rw [hP]
    exact h₁
  · obtain ⟨d,hd,hd'⟩ := slab_cap hy₂ hh hk he (by linarith) hreg
    refine ⟨d,hd,fun t => ?_⟩
    rw [maskedSum_univ]
    exact hd' t
  filter_upwards [eventually_ge_atTop n] with j hj
  have h := congrFun hdrop (j-n)
  simpa only [dropLetters,Nat.add_sub_of_le hj] using h

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def window (O : Set ℕ) (j t : ℕ) := (Ioc j t).filter (· ∈ O)

def credible (O : Set ℕ) (I D : ℝ) : Check :=
  fun m s Y => ∀ t ≥ m, ∀ j < t, window O j t ⊆ s →
    |∑ i ∈ window O j t, (Y i - I)| ≤ √(D*((window O j t).card:ℝ)*log t)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem score_windows (O : Set ℕ) (Y : ℕ → Ω → ℝ) {I a b : ℝ} (hab : a < b)
    (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc a b)
    (hv : ∀ i, (∫ ω, Y i ω ∂μ) = I) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ j < t,
      |∑ i ∈ window O j t, (Y i ω - I)| ≤ √(D*((window O j t).card:ℝ)*log t) := by
  obtain ⟨C,hc,h⟩ := bounded_absolute_tail hab hi hm hb hv
  let E := fun t j : ℕ => {ω | √(4*C*((window O j t).card:ℝ)*log t) <
    |∑ i ∈ window O j t, (Y i ω - I)|}
  have hs : Summable fun t : ℕ => μ.real (⋃ j ∈ range t, E t j) := by
    apply ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3:ℕ))).mul_left
      2).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have ht' : 1 < (t:ℝ) := by exact_mod_cast ht
    have ht₀ := zero_lt_one.trans ht'
    have hl := log_pos ht'
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range t, 2*(1/(t:ℝ)^4) := by
        apply sum_le_sum
        intro j _
        rcases (window O j t).eq_empty_or_nonempty with h₀|h₀
        · have he : E t j = ∅ := by simp [E,h₀]
          rw [he,measureReal_empty]
          positivity
        have hr : 0 < ((window O j t).card:ℝ) := by exact_mod_cast card_pos.mpr h₀
        refine (h _ _ hr (by linarith) _ (by positivity)).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Real.sq_sqrt (by positivity),← exp_log (by positivity : 0 < 1/(t:ℝ)^4),
          exp_le_exp,log_div one_ne_zero (by positivity),log_one,log_pow]
        push_cast
        exact le_of_eq (by field_simp; ring)
      _ = 2*(1/(t:ℝ)^3) := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
  have hs' := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs'
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [ae_eventually_notMem hs'] with ω hω
  filter_upwards [hω] with t ht j hj
  exact le_of_not_gt fun hh => ht (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,hh⟩)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint
set_option maxHeartbeats 1400000 in
include l in
theorem actual_passes (hq : ∀ j ∈ O, q j = b.ref)
    {W : ℝ} (hw : ∀ᵐ w ∂μ₀, -W ≤ w) (hpos : 0 < ∫ t, log t ∂m)
    {m₀ : ℝ} (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq,
      passes b z (credible O m₀ D) := by
  obtain ⟨Q,hQ,hz,hcopy,_,hs,hL,_⟩ := output_coupling b O q μ₀ l hq hw hpos
  obtain ⟨c,hc⟩ := (Set.finite_range (fun x => |info b x|)).bddAbove
  have hb' : ∀ᵐ y ∂infoLaw b (weights b), y ∈ Set.Icc (-|c|-1) (|c|+1) := by
    unfold infoLaw
    simp only [Set.mem_Icc]
    rw [ae_map_iff (measurable_of_countable (info b)).aemeasurable measurableSet_Icc]
    filter_upwards with x
    have hu : |info b x| ≤ c := hc (Set.mem_range_self x)
    obtain ⟨hl,hr'⟩ := abs_le.mp (hu.trans (le_abs_self _))
    exact ⟨by linarith,by linarith⟩

  let ν := infoLaw b (weights b)
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let Y := fun (i : ℕ) (x : ℕ → ℝ) => x i
  have hm (i : ℕ) : MeasurePreserving (Y i) P ν :=
    measurePreserving_eval_infinitePi (fun _ => ν) i
  have hi : iIndepFun Y P := iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id)
  have hv (i : ℕ) : (∫ x, Y i x ∂P) = m₀ := by
    have h := integral_map (μ:=P) (hm i).measurable.aemeasurable
      (measurable_id (α:=ℝ)).aestronglyMeasurable
    rw [(hm i).map_eq] at h
    exact h.symm.trans hinfo
  obtain ⟨D,hD,hd⟩ := score_windows O Y (by linarith [abs_nonneg c] : -|c|-1 < |c|+1)
    hi (fun i => (hm i).measurable) (fun i => (hm i).quasiMeasurePreserving.ae hb') hv
  have ha := (measurePreserving_snd.comp hcopy).quasiMeasurePreserving.ae hd
  have hsum := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hsum
  have : StandardBorelSpace A := by infer_instance
  have : StandardBorelSpace (I → A) := by infer_instance
  refine ⟨D,hD,image_full hz ?_⟩
  filter_upwards [ha,ae_eventually_notMem hsum] with z h₁ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.and h₂)
  filter_upwards [eventually_ge_atTop N] with m hm s hS t ht j hj hs'
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) (sum_congr rfl ?_))) ((hN t (hm.trans ht)).1 j hj)
  intro i hi'
  have hmem := hs' hi'
  rw [scores,ite_eq_left hmem]
  exact congrArg (fun x : ℝ => x-m₀) (hL i (mem_filter.mp hi').2 z (hN i (hm.trans (hS i hmem))).2)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I]

def cost (p q : Measure A) :=
  ∑ y : A, (√(p.real {y})-√(q.real {y}))^2 / 2

omit [MeasurableSingletonClass A] in
theorem cost_nonneg (p q : Measure A) : 0 ≤ cost p q :=
  sum_nonneg fun _ _ => by positivity

omit [MeasurableSingletonClass A] in
theorem cost_pos {p q : Measure A} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (h : p ≠ q) : 0 < cost p q := by
  have hx : ∃ y, √(p.real {y}) ≠ √(q.real {y}) := by
    by_contra! hn
    apply h
    apply Measure.ext_of_singleton
    intro y
    have he := (Real.sqrt_inj measureReal_nonneg measureReal_nonneg).mp (hn y)
    have hf := congrArg ENNReal.ofReal he
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hf
  obtain ⟨y,hy⟩ := hx
  exact sum_pos' (fun _ _ => by positivity)
    ⟨y,mem_univ _, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) (by norm_num)⟩

theorem root_mass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*√(q/p) = (p+q)/2 - (√p-√q)^2 / 2 := by
  have he : p*√(q/p) = √p*√q := by
    rcases hp.eq_or_lt with rfl|h
    · simp
    rw [Real.sqrt_div hq]
    have h' := Real.sqrt_pos.mpr h
    field_simp
    rw [Real.sq_sqrt hp,mul_comm]
  rw [he]
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]

def duel (p q : Measure A) (y : A) := exp (cost p q)*√(q.real {y}/p.real {y})

theorem duel_mean (p q : Measure A) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    (∫ y, duel p q y ∂p) ≤ 1 := by
  have h (ν : Measure A) [IsProbabilityMeasure ν] : ∑ y : A, ν.real {y} = 1 := by
    rw [sum_measureReal_singleton,coe_univ,probReal_univ]
  have he : (∫ y, √(q.real {y}/p.real {y}) ∂p) = 1-cost p q := by
    rw [integral_fintype (Integrable.of_finite)]
    simp only [smul_eq_mul,root_mass measureReal_nonneg measureReal_nonneg,sum_sub_distrib]
    rw [← sum_div,sum_add_distrib,h p,h q]
    unfold cost
    norm_num
  unfold duel
  rw [integral_const_mul,he]
  have hu : 1-cost p q ≤ exp (-cost p q) := by linarith [add_one_le_exp (-cost p q)]
  exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (by rw [← exp_add];simp)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] (b : Rows I A)
omit [MeasurableSingletonClass A] [Fintype A] in
theorem mass_pos {x : ℝ} {y : A} (h : 0 < b.ratio x y) : 0 < (b.row x).real {y} := by
  exact (div_pos_iff_of_pos_right (b.positive_real y)).mp h

omit [MeasurableSingletonClass A] in
theorem duel_log {x z : ℝ} {y : A} (hp : 0 < b.ratio x y) (hq : 0 < b.ratio z y) :
    0 < duel (b.row x) (b.row z) y ∧
    log (duel (b.row x) (b.row z) y) =
      cost (b.row x) (b.row z) + (log (b.ratio z y)-log (b.ratio x y))/2 := by
  have ha := mass_pos b hp
  have hb := mass_pos b hq
  have hr := b.positive_real y
  unfold duel
  refine ⟨by positivity,?_⟩
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_sqrt (by positivity),
    log_div hb.ne' ha.ne',ratio,ratio,log_div hb.ne' hr.ne',log_div ha.ne' hr.ne']
  ring

def contrast (s : Finset ℕ) (X Z : ℕ → ℝ) (y : Letters A) :=
  ∑ j ∈ s, (cost (b.row (X j)) (b.row (Z j)) +
    (log (b.ratio (Z j) (y j))-log (b.ratio (X j) (y j)))/2)

theorem contrast_tail (s : Finset ℕ) (X Z : ℕ → ℝ) (p : ℕ → Measure A)
    [∀ j, IsProbabilityMeasure (p j)] (hs : ∀ j ∈ s, p j = b.row (X j)) (u : ℝ) :
    (Measure.infinitePi p).real {y : Letters A | (∀ j ∈ s, 0 < b.ratio (X j) (y j) ∧
      0 < b.ratio (Z j) (y j)) ∧ u ≤ contrast b s X Z y} ≤ exp (-u) := by
  let g := fun j => duel (b.row (X j)) (b.row (Z j))
  obtain ⟨hn,hi,he⟩ := test_likelihood p s g
    (fun j _ y => by unfold g duel; positivity) (fun _ _ => Integrable.of_finite)
    (fun j hj => by rw [hs j hj]; exact duel_mean _ _)
  have hm := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (exp u)).trans he
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le).trans hm
  rintro y ⟨hp,hu⟩
  apply log_test s g y (fun j hj => (duel_log b (hp j hj).1 (hp j hj).2).1)
  exact hu.trans_eq (sum_congr rfl fun j hj => (duel_log b (hp j hj).1 (hp j hj).2).2.symm)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)

theorem row_period (x : ℝ) (k : ℤ) : b.row (x+k) = b.row x := by
  simp only [row,Int.fract_add_intCast]

theorem row_right (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, x ≤ y → y < x+δ → b.row y = b.row x := by
  let i := b.label (Int.fract x)
  have hx : Int.fract x ∈ Set.Ico (b.left i) (b.right i) :=
    ((b.partition _ ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩).2 i (mem_univ _)).mpr rfl
  refine ⟨b.right i-Int.fract x,sub_pos.mpr hx.2,?_⟩
  intro y hl hu
  let z := y - (⌊x⌋:ℝ)
  have hz : z ∈ Set.Ico (b.left i) (b.right i) := by
    unfold z
    have h₀ := hx.1
    rw [Int.fract] at h₀ hu
    exact ⟨by linarith,by linarith⟩
  have hz' : z ∈ Set.Ico (0:ℝ) 1 := ⟨(b.endpoints i).1.trans hz.1,
    hz.2.trans_le (b.endpoints i).2.2⟩
  have hi := ((b.partition z hz').2 i (mem_univ _)).mp hz
  calc
    _ = b.row (z + (⌊x⌋:ℝ)) := by rw [show z + (⌊x⌋:ℝ) = y from sub_add_cancel _ _]
    _ = b.row x := by rw [row_period,row,row,Int.fract_eq_self.mpr hz',← hi]

theorem affine_rigidity {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (u v : ℝ) (h : ∀ w, b.row (u+r*w) = b.row (v+w)) :
    ∃ q, ∀ x, b.row x = q := by
  let a := (u-r*v)/(1-r)
  have ha : u+r*(a-v) = a := by
    unfold a
    have hne : 1-r ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨δ,hd,hc⟩ := row_right b a
  have he (y : ℝ) (k : ℕ) : b.row (a+r^k*y) = b.row (a+y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hw := h (a-v+r^k*y)
      rw [show u+r*(a-v+r^k*y) = a+r^(k+1)*y by rw [pow_succ];linarith,
        show v+(a-v+r^k*y) = a+r^k*y by ring] at hw
      exact hw.trans ih
  refine ⟨b.row a,fun x => ?_⟩
  obtain ⟨n,hn⟩ := exists_int_gt (a-x)
  let y := x+(n:ℝ)-a
  have hy : 0 < y := by unfold y; linarith
  have hl : Tendsto (fun k : ℕ => r^k*y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const y
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds hd)).exists
  have hk' : r^k*y < δ := hk
  rw [← row_period b x n,show x+(n:ℝ) = a+y by unfold y;ring,← he y k]
  exact hc _ (le_add_of_nonneg_right (by positivity)) (by linarith)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)

def separates (w : ℝ) := {p : ℝ × ℝ × ℝ | b.row (p.1+p.2.2*w) ≠ b.row (p.2.1+w)}

theorem shift_exists (hn : ¬ ∃ q, ∀ x, b.row x = q) (p : ℝ × ℝ × ℝ)
    (hl : 0 < p.2.2) (hu : p.2.2 < 1) :
    ∃ w : ℝ, p ∈ interior (separates b w) := by
  have hh : ∃ w : ℝ, b.row (p.1+p.2.2*w) ≠ b.row (p.2.1+w) := by
    by_contra! h
    exact hn (affine_rigidity b hl hu _ _ h)
  obtain ⟨w,hw⟩ := hh
  obtain ⟨δ,hδ,h₁⟩ := row_right b (p.1+p.2.2*w)
  obtain ⟨ε,hε,h₂⟩ := row_right b (p.2.1+w)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hδ hε)
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  let X := fun q : ℝ × ℝ × ℝ => q.1+q.2.2*(w+d)
  let Y := fun q : ℝ × ℝ × ℝ => q.2.1+(w+d)
  have hx : Continuous X := by unfold X; fun_prop
  have hy : Continuous Y := by unfold Y; fun_prop
  have hx' : X p ∈ Set.Ioo (p.1+p.2.2*w) (p.1+p.2.2*w+δ) := by
    unfold X
    constructor <;> nlinarith
  have hy' : Y p ∈ Set.Ioo (p.2.1+w) (p.2.1+w+ε) := by
    unfold Y
    constructor <;> linarith
  refine ⟨w+d,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hx.continuousAt (isOpen_Ioo.mem_nhds hx'),
    hy.continuousAt (isOpen_Ioo.mem_nhds hy')] with q hq hq'
  change b.row (X q) ≠ b.row (Y q)
  rwa [h₁ _ hq.1.le hq.2,h₂ _ hq'.1.le hq'.2]

theorem shift_cover (hn : ¬ ∃ q, ∀ x, b.row x = q) {a d : ℝ} (ha : 0 < a) (hd : d < 1) :
    ∃ F : Finset ℝ, ∀ u v r : ℝ, a ≤ r → r ≤ d →
      ∃ w ∈ F, b.row (u+r*w) ≠ b.row (v+w) := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc a d
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : K ⊆ ⋃ w : ℝ, interior (separates b w) := by
    intro p hp
    exact Set.mem_iUnion.mpr (shift_exists b hn p (ha.trans_le hp.2.2.1) (hp.2.2.2.trans_lt hd))
  obtain ⟨F,hF⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨F,fun u v r hl hu => ?_⟩
  have hp : (Int.fract u,Int.fract v,r) ∈ K :=
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,hl,hu⟩
  obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hF hp)
  have he : b.row (Int.fract u+r*w) ≠ b.row (Int.fract v+w) := interior_subset h
  refine ⟨w,hw,?_⟩
  rw [← row_period b (u+r*w) (-⌊u⌋),← row_period b (v+w) (-⌊v⌋),
    Int.cast_neg,Int.cast_neg,show u+r*w+ -(⌊u⌋:ℝ) = Int.fract u+r*w by rw [Int.fract];ring,
    show v+w+ -(⌊v⌋:ℝ) = Int.fract v+w by rw [Int.fract];ring]
  exact he

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

include l in
theorem dense_compact :
    ∃ (K : Set ℝ) (c : ℝ), IsCompact K ∧ 0 < volume.real K ∧ 0 < c ∧
      ∀ E : Set ℝ, MeasurableSet E → c*volume.real (E ∩ K) ≤ m.real E := by
  let S := fun n : ℕ => {x : ℝ | 1/((n:ℝ)+1) ≤ l.ρ x}
  have h : ∃ n, 0 < volume (S n) := by
    by_contra! hn
    have hz : volume (⋃ n, S n) = 0 := measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hn n)
    have he : ∀ᵐ x ∂(volume : Measure ℝ), l.ρ x = 0 := by
      have hh : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ⋃ n, S n := by
        rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using hz
      filter_upwards [hh] with x hx
      by_contra h'
      obtain ⟨n,h₁⟩ := exists_nat_one_div_lt ((l.hb x).1.lt_of_ne (Ne.symm h'))
      exact hx (Set.mem_iUnion.mpr ⟨n,h₁.le⟩)
    have ho := l.weight MeasurableSet.univ
    rw [probReal_univ,setIntegral_univ,integral_congr_ae he,integral_zero] at ho
    exact one_ne_zero ho
  obtain ⟨n,hn⟩ := h
  have hS : MeasurableSet (S n) := measurableSet_le measurable_const l.hr
  obtain ⟨K,hK,hk,hv⟩ := hS.exists_lt_isCompact hn
  let c := 1/((n:ℝ)+1)
  refine ⟨K,c,hk,ENNReal.toReal_pos hv.ne' hk.measure_lt_top.ne,
    by unfold c; positivity,?_⟩
  intro E hm
  refine le_trans ?_ (measureReal_mono (Set.inter_subset_left (s:=E) (t:=K)))
  have hmeas := hm.inter hk.measurableSet
  rw [l.weight hmeas]
  have hi : IntegrableOn (fun _ : ℝ => c) (E ∩ K) :=
    integrableOn_const (measure_ne_top_of_subset Set.inter_subset_right hk.measure_lt_top.ne)
  have hle := setIntegral_mono_on hi l.hi.integrableOn hmeas (fun _ hx => hK hx.2)
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at hle

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem shift_volume {K : Set ℝ} (hk : IsCompact K) (hK : 0 < volume.real K)
    (F : Finset ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ T : ℝ in atTop, ∀ E : Set ℝ,
      (∀ x ∈ K, ∃ w ∈ F, x+w/T ∈ E) → β ≤ volume.real (E ∩ K) := by
  let β := volume.real K / (2*((F.card:ℝ)+1))
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨U,hku,hu,hfin,hc⟩ := hk.measurableSet.exists_isOpen_sdiff_lt (μ:=volume) hk.measure_lt_top.ne
    (ENNReal.ofReal_pos.mpr hb).ne'
  have hdist : volume.real (U \ K) ≤ β := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc.le).trans
      (ENNReal.toReal_ofReal hb.le).le
  obtain ⟨δ,hd,hsub⟩ := hk.exists_thickening_subset_open hu hku
  have he : ∀ᶠ T : ℝ in atTop, ∀ w ∈ F, |w/T| < δ := by
    refine (eventually_all_finset F).mpr ?_
    intro w _
    have hh : Tendsto (fun T : ℝ => w/T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [abs_zero] using hh.abs.eventually (gt_mem_nhds (by simpa using hd : |(0:ℝ)| < δ))
  refine ⟨β,hb,?_⟩
  filter_upwards [he] with T hT E h
  let W := (E ∩ K) ∪ (U \ K)
  have hW : W ⊆ U := by
    rintro x (hx|hx)
    · exact hku hx.2
    exact hx.1
  let V := fun w => (fun x : ℝ => x+w/T) ⁻¹' W
  have hv : K ⊆ ⋃ w ∈ F, V w := by
    intro x hx
    obtain ⟨w,hw,hw'⟩ := h x hx
    refine Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩
    by_cases h' : x+w/T ∈ K
    · exact Or.inl ⟨hw',h'⟩
    refine Or.inr ⟨hsub (Metric.mem_thickening_iff.mpr ⟨x,hx,?_⟩),h'⟩
    simpa only [Real.dist_eq,add_sub_cancel_left] using hT w hw
  have hfinite (w : ℝ) (_ : w ∈ F) : volume (V w) ≠ ⊤ := by
    unfold V
    rw [measure_preimage_add_right]
    exact ((measure_mono hW).trans_lt hfin).ne
  have heq (w : ℝ) : volume.real (V w) = volume.real W := by
    unfold V
    rw [measureReal_def,measure_preimage_add_right,measureReal_def]
  have h₀ := (measureReal_mono hv (measure_biUnion_ne_top (f:=V) F.finite_toSet hfinite)).trans
    (measureReal_biUnion_finset_le F V)
  simp only [heq,sum_const,nsmul_eq_mul] at h₀
  have hv' := (measureReal_union_le (E ∩ K) (U \ K) (μ:=volume)).trans
    (add_le_add_right hdist _)
  have hβ : β*(2*((F.card:ℝ)+1)) = volume.real K := div_mul_cancel₀ _ (by positivity)
  by_contra! hn
  have hh : volume.real W ≤ 2*β := hv'.trans (by linarith)
  linarith only [hb,h₀,hβ,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg F.card : (0:ℝ) ≤ F.card)]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (b : Rows I A)
    {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

theorem diff_meas (U V : ℝ) : MeasurableSet {x : ℝ | b.row (U*x) ≠ b.row (V*x)} := by
  let E := {ij : I × I | b.W ij.1 ≠ b.W ij.2}
  have he : MeasurableSet E := Set.to_countable E |>.measurableSet
  have h (v : ℝ) := (periodic_m b).comp (measurable_const.mul measurable_id :
    Measurable (fun x : ℝ => v*x))
  exact he.preimage ((h U).prodMk (h V))

include l in
theorem row_separation (hn : ¬ ∃ q, ∀ x, b.row x = q) {a d : ℝ} (ha : 0 < a) (hd : d < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, a ≤ r → r ≤ d →
      κ ≤ m.real {x : ℝ | b.row (r*T*x) ≠ b.row (T*x)} := by
  obtain ⟨K,c,hk,hK,hc,h⟩ := dense_compact l
  obtain ⟨F,hf⟩ := shift_cover b hn ha hd
  obtain ⟨β,hβ,hv⟩ := shift_volume hk hK F
  refine ⟨c*β,by positivity,?_⟩
  filter_upwards [hv,eventually_gt_atTop 0] with T hT ht r hr hr'
  refine le_trans (mul_le_mul_of_nonneg_left (hT _ ?_) hc.le) (h _ (diff_meas b _ _))
  intro x _
  obtain ⟨w,hw,hne⟩ := hf (r*T*x) (T*x) r hr hr'
  refine ⟨w,hw,?_⟩
  change b.row (r*T*(x+w/T)) ≠ b.row (T*(x+w/T))
  rwa [show r*T*(x+w/T) = r*T*x+r*w by field_simp,
    show T*(x+w/T) = T*x+w by field_simp]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I] (b : Rows I A)

theorem gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, b.row x ≠ b.row y →
        exp (-cost (b.row x) (b.row y)) ≤ 1-δ := by
  let L := fun ij : I × I => if b.W ij.1 = b.W ij.2 then (1:ℝ)
    else 1-exp (-cost (b.W ij.1) (b.W ij.2))
  have hp (ij) : 0 < L ij := by
    unfold L
    split
    · exact one_pos
    next h => exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (cost_pos h)))
  let S := insert 1 (univ.image L)
  have hn : S.Nonempty := ⟨1,mem_insert_self _ _⟩
  refine ⟨S.min' hn,?_,?_⟩
  · have ht := S.min'_mem hn
    rcases mem_insert.mp ht with h|h
    · rw [h]; exact one_pos
    obtain ⟨ij,_,he⟩ := mem_image.mp h
    rw [← he]
    exact hp ij
  intro x y h
  let ij := (b.label (Int.fract x),b.label (Int.fract y))
  have hl : S.min' hn ≤ L ij :=
    S.min'_le _ (mem_insert_of_mem (mem_image_of_mem L (mem_univ ij)))
  have he : L ij = 1-exp (-cost (b.row x) (b.row y)) := ite_eq_right h
  rw [he] at hl
  linarith

theorem cost_symm (p q : Measure A) : cost p q = cost q p := by
  exact sum_congr rfl fun _ _ => by rw [sub_sq_comm]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

omit [Fintype A] in
private theorem pair_m {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (φ : I × I → ℝ) :
    Measurable (fun x => φ (b.label (Int.fract (f x)), b.label (Int.fract (g x)))) :=
  (measurable_of_countable φ).comp (((periodic_m b).comp hf).prodMk ((periodic_m b).comp hg))

theorem cost_m {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    Measurable (fun x => cost (b.row (f x)) (b.row (g x))) :=
  pair_m b hf hg (fun ij => cost (b.W ij.1) (b.W ij.2))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (b : Rows I A)
    {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

set_option maxHeartbeats 1600000 in
include l in
theorem one_step (hn : ¬ ∃ q, ∀ x, b.row x = q) {a d : ℝ} (ha : 0 < a) (hd : d < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, a ≤ r → r ≤ d →
      (∫ x, exp (-cost (b.row (r*T*x)) (b.row (T*x))) ∂m) ≤ exp (-c) := by
  obtain ⟨δ,hδ,hl⟩ := gap b
  obtain ⟨κ,hκ,hg⟩ := row_separation b l hn ha hd
  refine ⟨δ*κ,mul_pos hδ hκ,?_⟩
  filter_upwards [hg] with T hT r hr hr'
  let E := {x : ℝ | b.row (r*T*x) ≠ b.row (T*x)}
  have he : MeasurableSet E := diff_meas b _ _
  let f := fun x : ℝ => exp (-cost (b.row (r*T*x)) (b.row (T*x)))
  have hf : Measurable f :=
    (cost_m b (f:=fun x : ℝ => r*T*x) (g:=fun x : ℝ => T*x) (by fun_prop) (by fun_prop)).neg.exp
  have hu (x) : f x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (cost_nonneg _ _))
  have hi : Integrable f m := Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_pos (show 0 < f x from exp_pos _)];exact hu x)
  have hj : Integrable (E.indicator (fun _ => δ)) m := (integrable_const _).indicator he
  have hle : f ≤ (fun _ => (1:ℝ)) - E.indicator (fun _ => δ) := by
    intro x
    rw [Pi.sub_apply]
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      exact hl _ _ h
    rw [Set.indicator_of_notMem h,sub_zero]
    exact hu x
  refine (integral_mono hi ((integrable_const _).sub hj) hle).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hj,integral_indicator_const _ he,
    integral_const,probReal_univ,one_smul,smul_eq_mul]
  have hh : κ ≤ m.real E := hT r hr hr'
  linarith only [mul_le_mul_of_nonneg_left hh hδ.le,add_one_le_exp (-(δ*κ))]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} [IsProbabilityMeasure m]

def many (G : ℕ → Scales → ℝ) (s : Finset ℕ) (x : Scales) :=
  ∏ j ∈ s, G j x

theorem iterate (G : ℕ → Scales → ℝ) (s : Finset ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ j ∈ s, Measurable (G j))
    (hb : ∀ j ∈ s, ∀ x, 0 ≤ G j x ∧ G j x ≤ 1)
    (hp : ∀ j ∈ s, ∀ k > j, ∀ x u, G j (Function.update x k u) = G j x)
    (he : ∀ j ∈ s, ∀ x, (∫ u, G j (Function.update x j u) ∂m) ≤ c) :
    (∫ x, many G s x ∂Measure.infinitePi (fun _ : ℕ => m)) ≤ c^s.card := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  induction s using Finset.induction_on_max with
  | empty => simp [many]
  | insert k s hlt ih =>
    have hk : k ∉ s := fun h => (hlt k h).false
    have hs : s ⊆ insert k s := subset_insert _ _
    have hI := ih (fun j hj => hm j (hs hj)) (fun j hj => hb j (hs hj))
      (fun j hj => hp j (hs hj)) (fun j hj => he j (hs hj))
    have hi (S : Finset ℕ) (hS : S ⊆ insert k s) : Integrable (many G S) P := by
      have ha : Measurable (many G S) :=
        Finset.measurable_fun_prod _ (fun j hj => hm j (hS hj))
      refine Integrable.mono' (integrable_const (1:ℝ)) ha.aestronglyMeasurable ?_
      filter_upwards with x
      rw [many,Real.norm_eq_abs,abs_of_nonneg (prod_nonneg
        (fun j hj => (hb j (hS hj) x).1) : 0 ≤ many G S x)]
      exact prod_le_one₀ (fun j hj => (hb j (hS hj) x).1) (fun j hj => (hb j (hS hj) x).2)
    obtain ⟨_,hr⟩ := resample_integral (fun _ => m) k (hi _ (Subset.refl _))
    have hleft := ((resample_letter (fun _ => m) k).integrable_comp_of_integrable
      (hi _ (Subset.refl _))).integral_prod_left
    rw [hr,card_insert_of_notMem hk,pow_succ]
    refine le_trans (integral_mono hleft ((hi s hs).mul_const c) ?_)
      (by rw [integral_mul_const];exact mul_le_mul_of_nonneg_right hI hc)
    intro x
    have hx (u : ℝ) : many G (insert k s) (Function.update x k u) =
        many G s x * G k (Function.update x k u) := by
      unfold many
      rw [prod_insert hk,mul_comm]
      exact congrArg (· * _) (prod_congr rfl fun j hj => hp j (hs hj) k (hlt j hj) x u)
    simp only [hx,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (he k (mem_insert_self _ _) x)
      (prod_nonneg fun j hj => (hb j (hs hj) x).1)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (b : Rows I A)
    {m : Measure ℝ} [IsProbabilityMeasure m]

def guard (t₀ r t x : ℝ) :=
  if t₀ ≤ t then exp (-cost (b.row (r*t*x)) (b.row (t*x))) else 0

theorem guarded_product {a d c t₀ : ℝ}
    (he : ∀ T ≥ t₀, ∀ r : ℝ, a ≤ r → r ≤ d →
      (∫ x, exp (-cost (b.row (r*T*x)) (b.row (T*x))) ∂m) ≤ exp (-c))
    (s : Finset ℕ) (T : ℕ → Scales → ℝ) (r : ℕ → ℝ)
    (hm : ∀ j ∈ s, Measurable (T j))
    (hp : ∀ j ∈ s, ∀ k ≥ j, ∀ x u, T j (Function.update x k u) = T j x)
    (hr : ∀ j ∈ s, a ≤ r j ∧ r j ≤ d) :
    (∫ x, many (fun j x => guard b t₀ (r j) (T j x) (x j)) s x
      ∂Measure.infinitePi (fun _ : ℕ => m)) ≤ exp (-c)^s.card := by
  refine iterate _ _ (exp_pos _).le ?_ ?_ ?_ ?_
  · intro j hj
    have ht := hm j hj
    have ha : Measurable (fun x : Scales => r j*T j x*x j) :=
      (measurable_const.mul ht).mul (measurable_pi_apply _)
    have hb : Measurable (fun x : Scales => T j x*x j) := ht.mul (measurable_pi_apply _)
    exact Measurable.ite (measurableSet_le measurable_const ht)
      (cost_m b ha hb).neg.exp measurable_const
  · intro j _ x
    unfold guard
    split
    · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (cost_nonneg _ _))⟩
    exact ⟨le_rfl,zero_le_one⟩
  · intro j hj k hk x u
    rw [hp j hj k hk.le,Function.update_of_ne hk.ne]
  intro j hj x
  simp only [hp j hj j le_rfl,Function.update_self,guard]
  by_cases h : t₀ ≤ T j x
  · simp only [ite_eq_left h]
    exact he _ h _ (hr _ hj).1 (hr _ hj).2
  simp only [ite_eq_right h,integral_zero]
  exact (exp_pos _).le

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] (b : Rows I A)

def contest (s : Finset ℕ) (X Z : ℕ → ℝ) (h : ℝ) : Set (Letters A) :=
  {y : Letters A | (∀ j ∈ s, 0 < b.ratio (X j) (y j) ∧ 0 < b.ratio (Z j) (y j)) ∧
    (∑ j ∈ s, log (b.ratio (X j) (y j))) ≤
      (∑ j ∈ s, log (b.ratio (Z j) (y j))) + 2*h}

theorem contest_tail (s : Finset ℕ) (X Z : ℕ → ℝ) (p : ℕ → Measure A)
    [∀ j, IsProbabilityMeasure (p j)] (hs : ∀ j ∈ s, p j = b.row (X j)) (h : ℝ) :
    (Measure.infinitePi p).real (contest b s X Z h) ≤
      exp h * ∏ j ∈ s, exp (-cost (b.row (X j)) (b.row (Z j))) := by
  rw [← exp_sum,sum_neg_distrib,← exp_add,show h + -(∑ j ∈ s, cost (b.row (X j)) (b.row (Z j))) =
    -((∑ j ∈ s, cost (b.row (X j)) (b.row (Z j)))-h) by ring]
  refine (measureReal_mono ?_).trans (contrast_tail b s X Z p hs _)
  rintro y ⟨hp,hy⟩
  refine ⟨hp,?_⟩
  unfold contrast
  rw [sum_add_distrib,← sum_div,sum_sub_distrib]
  linarith

omit [MeasurableSingletonClass A] [Fintype A] in
theorem check_score {O : Set ℕ} {m t i : ℕ} {s : Finset ℕ} {X Z : ℕ → ℝ}
    {I₀ D : ℝ} {z : Physical A} (ht : m ≤ t) (hi : i < t)
    (hs : window O i t ⊆ s)
    (hX : credible O I₀ D m s (scores b z s X))
    (hZ : credible O I₀ D m s (scores b z s Z))
    (hp : ∀ j ∈ s, 0 < b.ratio (X j) (z.2 j) ∧ 0 < b.ratio (Z j) (z.2 j)) :
    z.2 ∈ contest b (window O i t) X Z (√(D*((window O i t).card:ℝ)*log t)) := by
  refine ⟨fun j hj => hp j (hs hj),?_⟩
  have eq (W : ℕ → ℝ) :
      ∑ j ∈ window O i t, (scores b z s W j - I₀) =
        (∑ j ∈ window O i t, log (b.ratio (W j) (z.2 j))) - (window O i t).card*I₀ := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    congr 1
    exact sum_congr rfl fun j hj => ite_eq_left (hs hj)
  have ha := (abs_le.mp (hX t ht i hi hs)).2
  have hb := (abs_le.mp (hZ t ht i hi hs)).1
  rw [eq] at ha hb
  linarith

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {Ω : Type*} [MeasurableSpace Ω] {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]

def contest_event (s : Finset ℕ) (X Z : Ω → ℕ → ℝ)
    (T : ℕ → Ω → ℝ) (t₀ h : ℝ) : Set (Ω × Letters A) :=
  {z | (∀ j ∈ s, t₀ ≤ T j z.1) ∧ z.2 ∈ contest b s (X z.1) (Z z.1) h}

set_option maxHeartbeats 700000 in
omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem measurable_contest (s : Finset ℕ) (X Z : Ω → ℕ → ℝ)
    (T : ℕ → Ω → ℝ) (t₀ h : ℝ)
    (hx : ∀ j, Measurable fun x => X x j)
    (hz : ∀ j, Measurable fun x => Z x j)
    (ht : ∀ j ∈ s, Measurable (T j)) :
    MeasurableSet (contest_event b s X Z T t₀ h) := by
  have hm (F : Ω → ℕ → ℝ) (hf : ∀ j, Measurable fun x => F x j) (j : ℕ) :
      Measurable fun z : Ω × Letters A => b.ratio (F z.1 j) (z.2 j) := by
    have hh : Measurable (fun z : Ω × Letters A => (F z.1 j,z.2 j)) :=
      ((hf j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    have hm' := b.ratio_measurable.comp hh
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hm'
    exact hm'
  change MeasurableSet {z : Ω × Letters A | (∀ j ∈ s, t₀ ≤ T j z.1) ∧
    (∀ j ∈ s, 0 < b.ratio (X z.1 j) (z.2 j) ∧ 0 < b.ratio (Z z.1 j) (z.2 j)) ∧
    (∑ j ∈ s, log (b.ratio (X z.1 j) (z.2 j))) ≤
      (∑ j ∈ s, log (b.ratio (Z z.1 j) (z.2 j))) + 2*h}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun hj => measurableSet_le measurable_const
    ((ht j hj).comp measurable_fst)) ?_
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_lt measurable_const (hm X hx j)).inter
    (measurableSet_lt measurable_const (hm Z hz j))) ?_
  exact measurableSet_le (Finset.measurable_fun_sum _ fun j _ => (hm X hx j).log)
    ((Finset.measurable_fun_sum _ fun j _ => (hm Z hz j).log).add_const _)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]


set_option maxHeartbeats 1200000 in
theorem contest_probability {a d c t₀ : ℝ}
    (he : ∀ T ≥ t₀, ∀ r : ℝ, a ≤ r → r ≤ d →
      (∫ x, exp (-cost (b.row (r*T*x)) (b.row (T*x))) ∂m) ≤ exp (-c))
    (s : Finset ℕ) (X Z : Scales → ℕ → ℝ)
    (T : ℕ → Scales → ℝ) (r : ℕ → ℝ) (h : ℝ)
    (hx : ∀ j, Measurable fun x => X x j)
    (hz : ∀ j, Measurable fun x => Z x j)
    (hm : ∀ j ∈ s, Measurable (T j))
    (hp : ∀ j ∈ s, ∀ k ≥ j, ∀ x u, T j (Function.update x k u) = T j x)
    (hr : ∀ j ∈ s, a ≤ r j ∧ r j ≤ d)
    (ho : ∀ j ∈ s, ∀ x, X x j = r j*T j x*x j ∧ Z x j = T j x*x j ∨
      X x j = T j x*x j ∧ Z x j = r j*T j x*x j)
    (p : Scales → ℕ → Measure A) [∀ x j, IsProbabilityMeasure (p x j)]
    (hmp : Measurable fun x => Measure.infinitePi (p x))
    (hs : ∀ x, ∀ j ∈ s, p x j = b.row (X x j)) :
    ((Measure.infinitePi (fun _ : ℕ => m)) ⊗ₘ channelKernel p hmp).real
      (contest_event b s X Z T t₀ h) ≤ exp (h-c*s.card) := by
  let G := fun j (x : Scales) => guard b t₀ (r j) (T j x) (x j)
  let P := Measure.infinitePi (fun _ : ℕ => m)
  have hg (j : ℕ) (hj : j ∈ s) : Measurable (G j) := by
    have ha : Measurable (fun x : Scales => r j*T j x*x j) :=
      (measurable_const.mul (hm j hj)).mul (measurable_pi_apply _)
    have hb : Measurable (fun x : Scales => T j x*x j) := (hm j hj).mul (measurable_pi_apply _)
    exact Measurable.ite (measurableSet_le measurable_const (hm j hj))
      (cost_m b ha hb).neg.exp measurable_const
  have hgn (x : Scales) (j : ℕ) : 0 ≤ G j x := by unfold G guard; split <;> positivity
  have hi : Integrable (many G s) P := by
    have hu : Measurable (many G s) := Finset.measurable_fun_prod _ hg
    refine Integrable.mono' (integrable_const (1:ℝ)) hu.aestronglyMeasurable ?_
    filter_upwards with x
    rw [many,Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun j _ => hgn x j)]
    apply prod_le_one₀ (fun j _ => hgn x j)
    intro j _
    unfold G guard
    split
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (cost_nonneg _ _))
    exact zero_le_one
  rw [channel_event _ _ _ _ (measurable_contest b s X Z T t₀ h hx hz hm)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (hi.const_mul (exp h)) (ae_of_all _ ?_)).trans ?_
  · intro x
    change (Measure.infinitePi (p x)).real {y | (x,y) ∈ contest_event b s X Z T t₀ h} ≤
      exp h * many G s x
    by_cases ha : ∀ j ∈ s, t₀ ≤ T j x
    · have hh : many G s x =
          ∏ j ∈ s, exp (-cost (b.row (X x j)) (b.row (Z x j))) := by
        apply prod_congr rfl
        intro j hj
        unfold G guard
        rw [ite_eq_left (ha j hj)]
        rcases ho j hj x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · rw [h₁,h₂]
        rw [h₁,h₂,cost_symm]
      rw [hh]
      exact (measureReal_mono (fun _ h' => h'.2)).trans (contest_tail b s _ _ _ (hs x) _)
    have hn : {y | (x,y) ∈ contest_event b s X Z T t₀ h} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h' => ha h'.1)
    rw [hn,measureReal_empty]
    exact mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => hgn x j)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (guarded_product b he s T r hm hp hr) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (by congr 1; ring)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem mix {A : Type*} [MeasurableSpace A]
    (P μ : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (p : Scales × ℝ → ℕ → Measure A) [∀ x j, IsProbabilityMeasure (p x j)]
    (hp : Measurable fun x => Measure.infinitePi (p x))
    (E : Set (Physical A)) (he : MeasurableSet E) {C : ℝ}
    (h : ∀ w : ℝ, ((Measure.infinitePi fun _ : ℕ => P) ⊗ₘ
      channelKernel (fun x => p (x,w)) (hp.comp (measurable_id.prodMk measurable_const))).real
        {z : Scales × Letters A | ((z.1,w),z.2) ∈ E} ≤ C) :
    ((Measure.infinitePi fun _ : ℕ => P).prod μ ⊗ₘ channelKernel p hp).real E ≤ C := by
  let Q := Measure.infinitePi (fun _ : ℕ => P)
  let F := fun z : Scales × ℝ => (Measure.infinitePi (p z)).real {y | (z,y) ∈ E}
  have hm : Measurable F :=
    (Kernel.measurable_kernel_prodMk_left (κ:=channelKernel p hp) he).ennreal_toReal
  have hi : Integrable F (Q.prod μ) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F z from measureReal_nonneg)]
    exact measureReal_le_one
  rw [channel_event _ _ _ _ he]
  refine (integral_prod_symm F hi).le.trans ?_
  refine (integral_mono hi.integral_prod_right (integrable_const C) ?_).trans ?_
  · intro w
    have hw := h w
    have hh : MeasurableSet {z : Scales × Letters A | ((z.1,w),z.2) ∈ E} :=
      he.preimage (show Measurable (fun z : Scales × Letters A => ((z.1,w),z.2)) by fun_prop)
    rw [channel_event _ _ _ _ hh] at hw
    exact hw
  rw [integral_const,probReal_univ,one_smul]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def fast (w α : ℝ) (j : ℕ) (x : Scales) := max 1 α * productPhase x w (j-1)
def speed (α : ℝ) := min α α⁻¹

theorem phase_m (w : ℝ) (j : ℕ) : Measurable fun x : Scales => productPhase x w j := by
  unfold productPhase
  fun_prop

theorem fast_m (w α : ℝ) (j : ℕ) : Measurable (fast w α j) :=
  measurable_const.mul (phase_m w (j-1))

theorem fast_past (w α : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (k : ℕ) (hk : j ≤ k) (x : Scales) (u : ℝ) :
    fast w α j (Function.update x k u) = fast w α j x := by
  unfold fast productPhase
  congr 2
  exact prod_congr rfl fun i hi => Function.update_of_ne
    (by have := (mem_Icc.mp hi).2; omega : i ≠ k) _ _

theorem ordered_pair (w : ℝ) {α : ℝ} (ha : 0 < α) {j : ℕ} (hj : 1 ≤ j) (x : Scales) :
    productPhase x w j = speed α * fast w α j x * x j ∧
      α*productPhase x w j = fast w α j x * x j ∨
    productPhase x w j = fast w α j x * x j ∧
      α*productPhase x w j = speed α * fast w α j x * x j := by
  have he : productPhase x w j = productPhase x w (j-1)*x j := by
    unfold productPhase
    have hh := prod_Icc_succ_top (f:=x) (show 1 ≤ j-1+1 by omega)
    rw [Nat.sub_add_cancel hj] at hh
    rw [hh,mul_assoc]
  rcases le_total α 1 with h|h
  · right
    have h' : α ≤ α⁻¹ := h.trans (one_le_inv₀ ha |>.mpr h)
    simp only [fast,speed,max_eq_left h,min_eq_left h',one_mul,he,mul_assoc,and_self]
  left
  have h' : α⁻¹ ≤ α := (inv_le_one_of_one_le₀ h).trans h
  simp only [fast,speed,max_eq_right h,min_eq_right h',he]
  constructor <;> field_simp

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]



def race (s : Finset ℕ) (α t₀ h : ℝ) :=
  contest_event b s (fun z : Scales × ℝ => productPhase z.1 z.2)
    (fun z j => α*productPhase z.1 z.2 j) (fun j z => fast z.2 α j z.1) t₀ h

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem race_meas (s : Finset ℕ) (α t₀ h : ℝ) : MeasurableSet (race b s α t₀ h) := by
  apply measurable_contest
  · intro j
    unfold productPhase
    fun_prop
  · intro j
    unfold productPhase
    fun_prop
  intro j _
  unfold fast productPhase
  fun_prop

variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

set_option maxHeartbeats 1600000 in
include l in
theorem race_bound (hq : ∀ j ∈ O, q j = b.ref) (hn : ¬ ∃ q, ∀ x, b.row x = q)
    {a d : ℝ} (ha : 0 < a) (hd : d < 1) :
    ∃ c t₀ : ℝ, 0 < c ∧ ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j ∧ j ∈ O) →
      ∀ α : ℝ, 0 < α → a ≤ speed α → speed α ≤ d → ∀ h : ℝ,
      (b.experiment O q (fun _ => m) μ₀ hq).real (race b s α t₀ h) ≤ exp (h-c*s.card) := by
  obtain ⟨c,hc,he⟩ := one_step b l hn ha hd
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp he
  refine ⟨c,t₀,hc,?_⟩
  intro s hs α hα hl hu h
  refine mix m μ₀ (b.law O q) (b.law_measurable O q hq) _ (race_meas b s α t₀ h) ?_
  intro w
  have hp : Measurable (fun x : Scales => Measure.infinitePi (b.law O q (x,w))) :=
    (b.law_measurable O q hq).comp (measurable_id.prodMk measurable_const)
  exact contest_probability b ht s (fun x => productPhase x w)
    (fun x j => α*productPhase x w j) (fast w α) (fun _ => speed α) h (phase_m w)
    (fun j => measurable_const.mul (phase_m w j)) (fun j _ => fast_m w α j)
    (fun j hj => fast_past w α (hs j hj).1) (fun _ _ => ⟨hl,hu⟩)
    (fun j hj => ordered_pair w hα (hs j hj).1) (fun x => b.law O q (x,w)) hp
    (fun x j hj => ite_eq_left (hs j hj).2)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def ratios (a d : ℝ) (k t : ℕ) :=
  ((range (t^k) ×ˢ range (t^k)).image (fun p : ℕ × ℕ =>
    ((p.1:ℝ)+1)/((p.2:ℝ)+1))).filter fun α => a ≤ speed α ∧ speed α ≤ d

theorem ratio_mem {a d : ℝ} {k t p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hp' : p ≤ t^k) (hq' : q ≤ t^k)
    (hl : a ≤ speed ((p:ℝ)/q)) (hu : speed ((p:ℝ)/q) ≤ d) :
    (p:ℝ)/q ∈ ratios a d k t := by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(p-1,q-1),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩,hl,hu⟩
  simp only [Nat.cast_sub hp,Nat.cast_sub hq,Nat.cast_one,sub_add_cancel]

theorem ratio_count (a d : ℝ) (k t : ℕ) : (ratios a d k t).card ≤ t^(2*k) := by
  unfold ratios
  apply card_filter_le _ _ |>.trans
  apply card_image_le.trans
  rw [card_product,card_range,two_mul,pow_add]

theorem ratio_positive {a d α : ℝ} {k t : ℕ} (h : α ∈ ratios a d k t) : 0 < α := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  positivity

theorem threshold {D c : ℝ} (hd : 0 < D) (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ N : ℕ, C*log t ≤ (N:ℝ) →
      exp (√(D*(N:ℝ)*log t)-c*N) ≤ 1/(t:ℝ)^(2*k+3) := by
  let A := 4*D/c^2
  let M := ((2*k+3:ℕ):ℝ)
  let B := 2*M/c
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B M; positivity
  refine ⟨A+B,add_pos ha hb,?_⟩
  intro t ht N hn
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hl := log_nonneg ht'
  have hu : A*log t ≤ (N:ℝ) := by nlinarith
  have hv : B*log t ≤ (N:ℝ) := by nlinarith
  unfold A at hu
  unfold B at hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu hv
  have hs : √(D*(N:ℝ)*log t) ≤ c*N/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  rw [← exp_log (by positivity : 0 < 1/(t:ℝ)^(2*k+3)),exp_le_exp,log_div one_ne_zero
    (by positivity),log_one,log_pow]
  unfold M at hv
  linarith only [hs,hv]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem polynomial_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) (a d : ℝ)
    (E : ℕ → ℕ → ℝ → Set Ω)
    (h : ∀ t : ℕ, 1 ≤ t → ∀ j < t, ∀ α ∈ ratios a d k t,
      μ.real (E t j α) ≤ 1/(t:ℝ)^(2*k+3)) :
    ∀ᵐ z ∂μ, ∀ᶠ t : ℕ in atTop, ∀ j < t, ∀ α ∈ ratios a d k t, z ∉ E t j α := by
  let F := fun t j => ⋃ α ∈ ratios a d k t, E t j α
  have hs : Summable fun t : ℕ => μ.real (⋃ j ∈ range t, F t j) := by
    apply (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range t, (t:ℝ)^(2*k)*(1/(t:ℝ)^(2*k+3)) := by
        apply sum_le_sum
        intro j hj
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (sum_le_sum (h t ht j (mem_range.mp hj))).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ratio_count a d k t) (by positivity)
      _ = 1/(t:ℝ)^2 := by
        rw [sum_const,card_range,nsmul_eq_mul,pow_add]
        field_simp
  have hs' := hs.tsum_ofReal_ne_top
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs'
  filter_upwards [ae_eventually_notMem hs'] with z hz
  filter_upwards [hz] with t ht j hj α hα h'
  exact ht (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,Set.mem_iUnion₂.mpr ⟨α,hα,h'⟩⟩)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]




variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

def radius (D : ℝ) (O : Set ℕ) (j t : ℕ) := √(D*((window O j t).card:ℝ)*log t)

include l in
theorem no_races (hq : ∀ j ∈ O, q j = b.ref) (hn : ¬ ∃ q, ∀ x, b.row x = q)
    {a d D : ℝ} (ha : 0 < a) (hd : d < 1) (hD : 0 < D) (k : ℕ) :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq,
      ∀ᶠ t : ℕ in atTop, ∀ j < t, C*log t ≤ ((window O j t).card:ℝ) →
        ∀ α ∈ ratios a d k t, z ∉ race b (window O j t) α t₀ (radius D O j t) := by
  obtain ⟨c,t₀,hc,h⟩ := race_bound b O μ₀ l hq hn ha hd
  obtain ⟨C,hC,h'⟩ := threshold hD hc k
  let E := fun (t j : ℕ) (α : ℝ) =>
    if C*log t ≤ ((window O j t).card:ℝ) then race b (window O j t) α t₀ (radius D O j t) else ∅
  let P := b.experiment O q (fun _ => m) μ₀ hq
  have hh (t : ℕ) (ht : 1 ≤ t) (j : ℕ) (_ : j < t) (α : ℝ) (hα : α ∈ ratios a d k t) :
      P.real (E t j α) ≤ 1/(t:ℝ)^(2*k+3) := by
    unfold E
    split
    next he =>
      refine (h _ ?_ α (ratio_positive hα) (mem_filter.mp hα).2.1 (mem_filter.mp hα).2.2 _).trans
        (h' t ht _ he)
      intro i hi
      obtain ⟨hu,ho⟩ := mem_filter.mp hi
      have := (mem_Ioc.mp hu).1
      exact ⟨by omega,ho⟩
    rw [measureReal_empty]
    positivity
  refine ⟨C,t₀,hC,?_⟩
  filter_upwards [polynomial_union P k a d E hh] with z hz
  filter_upwards [hz] with t ht j hj hs α hα
  simpa only [E,ite_eq_left hs] using ht j hj α hα

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem past_large {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    (hpos : 0 < ∫ t, log t ∂m) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), ∀ w t₀ : ℝ,
      ∀ᶠ j : ℕ in atTop, ∀ α : ℝ, t₀ ≤ fast w α j x := by
  let χ := ∫ t, log t ∂m
  have he : 0 < χ/4 := div_pos hpos (by norm_num)
  obtain ⟨K,hK,h⟩ := regular_ae l he (show χ = ∫ t, log t ∂m from rfl)
  filter_upwards [h] with x hx w t₀
  have hh : 0 < χ-2*(χ/4) := by linarith
  have hh' := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ha := hh'.eventually (eventually_ge_atTop ((t₀-w)/(χ-2*(χ/4))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.and (slopes hK he hx.2))
  filter_upwards [eventually_ge_atTop (N+1)] with j hj α
  obtain ⟨ht,hu,_⟩ := hN (j-1) (by omega)
  unfold fast
  rw [prod_phase_exp hx.1]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _))
  change t₀ ≤ exp (w + total x (j-1))
  linarith only [hu,(div_le_iff₀ hh).mp ht,add_one_le_exp (w+total x (j-1))]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]




variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

include l in
theorem no_contest (hq : ∀ j ∈ O, q j = b.ref) (hn : ¬ ∃ q, ∀ x, b.row x = q)
    (hpos : 0 < ∫ t, log t ∂m) {a d D : ℝ} (ha : 0 < a) (hd : d < 1)
    (hD : 0 < D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq,
      ∃ N : ℕ, ∀ t j : ℕ, N ≤ j → j < t → C*log t ≤ ((window O j t).card:ℝ) →
        ∀ α ∈ ratios a d k t, z.2 ∉ contest b (window O j t)
          (productPhase z.1.1 z.1.2) (fun i => α*productPhase z.1.1 z.1.2 i) (radius D O j t) := by
  obtain ⟨C,t₀,hC,h⟩ := no_races b O μ₀ l hq hn ha hd hD k
  refine ⟨C,hC,?_⟩
  filter_upwards [h,(b.scales O q hq (fun _ => m) μ₀).quasiMeasurePreserving.ae
    (past_large l hpos)] with z hz hgt
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hgt z.1.2 t₀)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hz
  refine ⟨max M N,?_⟩
  intro t j hj ht hs α hα h'
  apply hM t (by omega) j ht hs α hα
  refine ⟨?_,h'⟩
  intro i hi
  have := (mem_Ioc.mp (mem_filter.mp hi).1).1
  exact hN i (by omega) α

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def clearance (k : ℕ) (L : ℝ) (t : ℕ) := 1/(L*(t:ℝ)^(2*k+3))

def avoids (a d c L : ℝ) (k : ℕ) (u : ℕ → ℝ) (x : ℝ) :=
  ∀ᶠ t : ℕ in atTop, ∀ i : ℕ, i < t → ∀ α : ↥(ratios a d k t),
    1 ≤ α.val*u (i+1) → clearance k L t < |Int.fract (α.val*u (i+1)*x)-c|

variable {m : Measure ℝ} [IsProbabilityMeasure m]

def cutScale (l : BandLaw m) := (l.d+1)*(2*l.M)+1

omit [IsProbabilityMeasure m] in
theorem positive_cutScale (l : BandLaw m) : 0 < cutScale l := by
  have := l.height
  have := l.ha.trans_le l.had
  unfold cutScale
  positivity

theorem avoid_ratios (l : BandLaw m) (a d c : ℝ) (k : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x ∂m, avoids a d c (cutScale l) k u x := by
  let E := fun (t i : ℕ) (α : ℝ) =>
    {x : ℝ | 1 ≤ α*u (i+1) ∧ |Int.fract (α*u (i+1)*x)-c| ≤ clearance k (cutScale l) t}
  have h (t : ℕ) (ht : 1 ≤ t) (i : ℕ) (_ : i < t) (α : ℝ) (_ : α ∈ ratios a d k t) :
      m.real (E t i α) ≤ 1/(t:ℝ)^(2*k+3) := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    have hL := positive_cutScale l
    have he : 0 < clearance k (cutScale l) t := by unfold clearance; positivity
    by_cases hu : 1 ≤ α*u (i+1)
    · refine (measureReal_mono (fun _ hx => hx.2)).trans ((cut_bound l hu he.le c).trans ?_)
      refine (mul_le_mul_of_nonneg_right (show (l.d+1)*(2*l.M) ≤ cutScale l by
        unfold cutScale; linarith) he.le).trans ?_
      unfold clearance
      exact le_of_eq (by field_simp)
    simp only [E,hu,false_and,Set.ofPred_false,measureReal_empty]
    positivity
  filter_upwards [polynomial_union m k a d E h] with x hx
  filter_upwards [hx] with t ht i hi α hu
  exact lt_of_not_ge fun h' => ht i hi α.val α.property ⟨hu,h'⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem avoids_meas {Ω : Type*} [MeasurableSpace Ω] (a d c L : ℝ) (k : ℕ)
    (u : Ω → ℕ → ℝ) (x : Ω → ℝ) (hu : ∀ n, Measurable fun z => u z n) (hx : Measurable x) :
    MeasurableSet {z | avoids a d c L k (u z) (x z)} := by
  have hfr : Measurable (Int.fract : ℝ → ℝ) := by
    have hf : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable fun k => by
      rw [Int.preimage_floor_singleton]; exact measurableSet_Ico
    exact measurable_id.sub ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp hf)
  simp only [avoids,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i => ?_
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun α => ?_
  have hv := (measurable_const (a:=α.val)).mul (hu (i+1))
  simp only [imp_iff_not_or,Set.ofPred_or]
  exact (measurableSet_le measurable_const hv).compl.union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hfr.comp (hv.mul hx)).sub_const c)))

theorem avoid_many {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (a d c : ℝ) (k : ℕ) :
    ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => m)).prod μ₀, avoids a d c (cutScale l) k (rest z.1 z.2) (z.1 1) := by
  let M := Measure.infinitePi (fun _ : ℕ => m)
  have hm := avoids_meas a d c (cutScale l) k (fun z : Scales × ℝ => rest z.1 z.2)
    (fun z => z.1 1) rest_m (by fun_prop)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  have hh := avoids_meas a d c (cutScale l) k (fun z : ℝ × Scales => rest z.2 z.1)
    (fun z => z.2 1) (fun t => (rest_m t).comp measurable_swap) (by fun_prop)
  have ha : ∀ᵐ z ∂μ₀.prod M, avoids a d c (cutScale l) k (rest z.2 z.1) (z.2 1) := by
    apply (Measure.ae_prod_iff_ae_ae hh).mpr
    filter_upwards with w
    have hg := resample_letter (fun _ : ℕ => m) 1
    have hmw := avoids_meas a d c (cutScale l) k (fun x => rest x w) (fun x => x 1)
      (fun t => (rest_m t).comp (measurable_id.prodMk measurable_const)) (measurable_pi_apply _)
    rw [← show (M.prod m).map (fun z => Function.update z.1 1 z.2) = M from hg.map_eq,
      ae_map_iff hg.measurable.aemeasurable hmw]
    apply (Measure.ae_prod_iff_ae_ae (hmw.preimage hg.measurable)).mpr
    filter_upwards with x
    have he (y : ℝ) : rest (Function.update x 1 y) w = rest x w := by
      funext t
      unfold rest
      congr 1
      exact prod_congr rfl fun j hj => Function.update_of_ne
        (show j ≠ 1 by have := (mem_Icc.mp hj).1; omega) _ _
    filter_upwards [avoid_ratios l a d c k (rest x w)] with y hy
    simpa only [he,Function.update_self] using hy
  exact (Measure.ae_prod_iff_ae_ae hm).mp (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem rest_large {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)
    (hpos : 0 < ∫ t, log t ∂m) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), ∀ w : ℝ,
      ∀ᶠ i : ℕ in atTop, ∀ α : ℝ, a ≤ α → 1 ≤ α*rest x w i := by
  have hm : MeasurePreserving (fun x : Scales => x 1)
      (Measure.infinitePi (fun _ : ℕ => m)) m :=
    measurePreserving_eval_infinitePi (fun _ => m) 1
  filter_upwards [past_large l hpos,hm.quasiMeasurePreserving.ae l.positive] with x hx hx' w
  have hp : 0 < x 1 := hx'.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx w (x 1/a))
  filter_upwards [eventually_ge_atTop (N+1)] with i hi α hα
  have ht := hN (i+1) (by omega) 1
  simp only [fast,max_self,one_mul,Nat.add_sub_cancel,← split_first _ _ _ (by omega : 1 ≤ i)] at ht
  have hu : 1 ≤ a*rest x w i := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [(div_le_iff₀ ha).mp ht]
  have hv : 0 < rest x w i := pos_of_mul_pos_right (zero_lt_one.trans_le hu) ha.le
  exact hu.trans (mul_le_mul_of_nonneg_right hα hv.le)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]




variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]


omit [MeasurableSpace I] [MeasurableSingletonClass I] in
include l in
theorem protected_ratios (hq : ∀ j ∈ O, q j = b.ref) (hpos : 0 < ∫ t, log t ∂m)
    {a : ℝ} (ha : 0 < a) (d : ℝ) (k : ℕ) :
    ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, ∃ N : ℕ, ∀ t i : ℕ, N < i → i ≤ t →
      ∀ α ∈ ratios a d k t, ∀ y : ℝ,
        |y-α*productPhase z.1.1 z.1.2 i| ≤ clearance k (cutScale l) t →
        b.row y = b.row (α*productPhase z.1.1 z.1.2 i) := by
  have hm : MeasurePreserving Prod.fst (b.experiment O q (fun _ => m) μ₀ hq)
      ((Measure.infinitePi (fun _ => m)).prod μ₀) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hl := ae_all_iff.mpr (fun i => avoid_many l μ₀ a d (b.left i) k)
  have hr := ae_all_iff.mpr (fun i => avoid_many l μ₀ a d (b.right i) k)
  filter_upwards [hm.quasiMeasurePreserving.ae hl,hm.quasiMeasurePreserving.ae hr,
    (b.scales O q hq (fun _ => m) μ₀).quasiMeasurePreserving.ae
      (rest_large l hpos ha)] with z h₁ h₂ hg
  unfold avoids at h₁ h₂
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_all.mpr h₁).and (eventually_all.mpr h₂))
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hg z.1.2)
  refine ⟨max M P,?_⟩
  intro t i hi ht α hα y hy
  have hh := hM t (by omega)
  have hu := hP i (by omega) α ((mem_filter.mp hα).2.1.trans (min_le_left _ _))
  apply safe_row b hy
  · intro j
    have h := hh.1 j (i-1) (by omega) ⟨α,hα⟩
    simp only [Nat.sub_add_cancel (show 1 ≤ i by omega),mul_assoc,split_first _ _ i (by omega)] at h
    exact h hu
  intro j
  have h := hh.2 j (i-1) (by omega) ⟨α,hα⟩
  simp only [Nat.sub_add_cancel (show 1 ≤ i by omega),mul_assoc,split_first _ _ i (by omega)] at h
  exact h hu

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] {b : Rows I A}
    {O : Set ℕ} {m j t : ℕ} {z : Physical A} {s : Finset ℕ} {I₀ D : ℝ} {X Z Y : ℕ → ℝ}

theorem restrict_test (hs : window O j t ⊆ s)
    (hZ : credible O I₀ D m s (scores b z s Z))
    (he : ∀ i ∈ window O j t, b.row (Z i) = b.row (Y i)) :
    credible O I₀ D m (window O j t) (scores b z (window O j t) Y) := by
  intro u hu v hv hh
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) (sum_congr rfl ?_)))
    (hZ u hu v hv (hh.trans hs))
  intro i hi
  rw [scores,ite_eq_left (hh hi),scores,ite_eq_left (hs (hh hi)),ratio,ratio,he i (hh hi)]

theorem proxy_contest (ht : m ≤ t) (hj : j < t) (hs : window O j t ⊆ s)
    (hX : credible O I₀ D m (window O j t) (scores b z (window O j t) X))
    (hp : ∀ i ∈ window O j t, 0 < b.ratio (X i) (z.2 i))
    (hZ : credible O I₀ D m s (scores b z s Z))
    (hz : ∀ i ∈ s, 0 < b.ratio (Z i) (z.2 i))
    (he : ∀ i ∈ window O j t, b.row (Z i) = b.row (Y i)) :
    z.2 ∈ contest b (window O j t) X Y (radius D O j t) := by
  refine check_score b ht hj (Subset.refl _) hX (restrict_test hs hZ he) ?_
  intro i hi
  refine ⟨hp i hi,?_⟩
  rw [ratio,← he i hi]
  exact hz i (hs hi)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype A] [Fintype I]
    [MeasurableSingletonClass A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (b : Rows I A) {m : Measure ℝ} [IsProbabilityMeasure m]




variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]


def separated (b : Rows I A) (O : Set ℕ) (z : Physical A)
    (I₀ D a d C L : ℝ) (k : ℕ) :=
  ∃ N : ℕ, ∀ t j : ℕ, N ≤ j → j < t → C*log t ≤ ((window O j t).card:ℝ) →
    ∀ s : Finset ℕ, window O j t ⊆ s → ∀ Z : ℕ → ℝ,
    (∀ i ∈ s, 0 < b.ratio (Z i) (z.2 i)) →
    credible O I₀ D j s (scores b z s Z) →
    ∀ α ∈ ratios a d k t, ∃ i ∈ window O j t,
      clearance k L t < |Z i-α*productPhase z.1.1 z.1.2 i|

include l in
theorem separation (hq : ∀ j ∈ O, q j = b.ref) (hn : ¬ ∃ q, ∀ x, b.row x = q)
    (hpos : 0 < ∫ t, log t ∂m) {a d D I₀ : ℝ} (ha : 0 < a) (hd : d < 1)
    (hD : 0 < D) (k : ℕ)
    (hp : ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, passes b z (credible O I₀ D)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq,
      separated b O z I₀ D a d C (cutScale l) k := by
  obtain ⟨C,hC,h⟩ := no_contest b O μ₀ l hq hn hpos ha hd hD k
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hp,protected_ratios b O μ₀ l hq hpos ha d k,
    b.positive_output O q hq (fun _ => m) μ₀] with z hz hpass hprot htrue
  obtain ⟨M,hM⟩ := hz
  obtain ⟨N,hN⟩ := hprot
  obtain ⟨P,hP⟩ := eventually_atTop.mp hpass
  refine ⟨max M (max N P),?_⟩
  intro t j hj ht hs s hsub Z hZ htest α hα
  by_contra! hfail
  have hmem (i : ℕ) (hi : i ∈ window O j t) := mem_Ioc.mp (mem_filter.mp hi).1
  apply hM t j (by omega) ht hs α hα
  refine proxy_contest ht.le ht hsub (hP j (by omega) _ (fun i hi => (hmem i hi).1.le))
    ?_ htest hZ ?_
  · intro i hi
    simpa only [Rows.factor,Rows.step,ite_eq_left (mem_filter.mp hi).2] using htrue i
  intro i hi
  have hi' := hmem i hi
  exact hN t i (by omega) hi'.2 α hα _ (hfail i hi)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem shadow {x : Scales} {H χ ε K L : ℝ} (hg : goodPath H x) (hh : ε ≤ χ)
    (hr : regular (total x) χ ε K) (hL : 0 < L) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ i : ℕ, i ≤ t → ∀ w α v : ℝ,
    |v-α*exp w| ≤ exp (-total x t-(K+(2*k+3:ℕ)+1)*log t) →
    |v*exp (total x i)-α*productPhase x w i| ≤ clearance k L t := by
  filter_upwards [hr,eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop L)] with t ht ht₁ htL i hi w α v hv
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast ht₁
  have hu := (abs_le.mp (ht i hi)).1
  have ha := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (Nat.cast_le.mpr hi : (i:ℝ) ≤ t))
  rw [total,prod_phase_exp hg,exp_add,← mul_assoc,← mul_sub_right_distrib,abs_mul,
    abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans ?_
  unfold clearance
  rw [← exp_add,← exp_log (by positivity : 0 < 1/(L*(t:ℝ)^(2*k+3))),exp_le_exp,
    log_div one_ne_zero (by positivity),log_one,log_mul hL.ne' (by positivity),log_pow]
  unfold total at *
  linarith only [hu,ha,log_le_log hL htL]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def apart (a x v : ℝ) := 2*a*x ≤ v ∧ 2*a*v ≤ x ∧ 3*a*x ≤ |v-x|

theorem speed_bounds {a x v α : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hx : 0 < x)
    (hv : apart a x v) (he : |v-α*x| ≤ a*x) :
    a ≤ speed α ∧ speed α ≤ 1-a := by
  obtain ⟨h₁,h₂,h₃⟩ := hv
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hal : a ≤ α := le_of_mul_le_mul_right (by linarith) hx
  have hp := ha.trans_le hal
  have hu' : a*α ≤ 1 := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [h₂,mul_le_mul_of_nonneg_left (show α*x ≤ v+a*x by linarith) ha.le,
      mul_le_mul_of_nonneg_right (show a*a ≤ 1/2 by nlinarith) hx.le]
  refine ⟨le_min hal (by rw [← one_div,le_div_iff₀ hp]; exact hu'),?_⟩
  rcases le_abs.mp h₃ with h|h
  · refine (min_le_right α _).trans ((inv_le_iff_one_le_mul₀ hp).mpr ?_)
    have hh : 1+2*a ≤ α := le_of_mul_le_mul_right (by linarith) hx
    nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-a)]
  exact (min_le_left α _).trans (le_of_mul_le_mul_right (by linarith) hx)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem reduce_integer {x v ε : ℝ} (hx : ε < x) (hv : ε < v) (he : 0 ≤ ε)
    {p q : ℤ} (hne : p ≠ 0 ∨ q ≠ 0) (h : |(p:ℝ)*x+(q:ℝ)*v| ≤ ε) :
    1 ≤ p.natAbs ∧ 1 ≤ q.natAbs ∧ |v-(p.natAbs:ℝ)/q.natAbs*x| ≤ ε := by
  have hp := he.trans_lt hx
  have hq := he.trans_lt hv
  have hb : |(q.natAbs:ℝ)*v-(p.natAbs:ℝ)*x| ≤ ε := by
    have hh := abs_abs_sub_abs_le_abs_sub ((q:ℝ)*v) (-((p:ℝ)*x))
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq,sub_neg_eq_add,add_comm] at hh
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh.trans h
  have hp' : 1 ≤ p.natAbs := by
    by_contra! h₀
    have hp₀ : p.natAbs = 0 := by omega
    have hq₁ : (1:ℝ) ≤ q.natAbs := by exact_mod_cast (show 1 ≤ q.natAbs by omega)
    rw [hp₀,Nat.cast_zero,zero_mul,sub_zero] at hb
    linarith [le_abs_self ((q.natAbs:ℝ)*v),le_mul_of_one_le_left hq.le hq₁]
  have hq' : 1 ≤ q.natAbs := by
    by_contra! h₀
    have hq₀ : q.natAbs = 0 := by omega
    have hp₁ : (1:ℝ) ≤ p.natAbs := by exact_mod_cast hp'
    rw [hq₀,Nat.cast_zero,zero_mul,zero_sub,abs_neg] at hb
    linarith [le_abs_self ((p.natAbs:ℝ)*x),le_mul_of_one_le_left hp.le hp₁]
  have hq₁ : (1:ℝ) ≤ q.natAbs := by exact_mod_cast hq'
  have hq₂ := zero_lt_one.trans_le hq₁
  refine ⟨hp',hq',?_⟩
  rw [show v-(p.natAbs:ℝ)/q.natAbs*x =
    ((q.natAbs:ℝ)*v-p.natAbs*x)/q.natAbs by field_simp,
    abs_div,abs_of_pos hq₂,div_le_iff₀ hq₂]
  exact hb.trans (le_mul_of_one_le_right he hq₁)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def tolerance (S : ℕ → ℝ) (B : ℝ) (t : ℕ) := exp (-S t-B*log t)

theorem small_tolerance {χ ε K B a : ℝ} {x : Scales} (hk : 0 < K)
    (he : 0 < ε) (hh : 2*ε < χ) (hb : 0 < B)
    (hr : regular (total x) χ ε K) (ha : 0 < a) (w : ℝ) :
    ∀ᶠ t : ℕ in atTop, tolerance (total x) B t < a*exp w := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((-log a-w)/(χ-2*ε)))
  filter_upwards [h,slopes hk he hr,eventually_ge_atTop 1] with t ht hu ht'
  have hl := log_nonneg (Nat.one_le_cast.mpr ht' : (1:ℝ) ≤ t)
  rw [tolerance,← exp_log ha,← exp_add,exp_lt_exp]
  linarith only [hu.1,(div_lt_iff₀ (sub_pos.mpr hh)).mp ht,mul_nonneg hb.le hl]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def free (x v δ : ℝ) (R : ℕ) :=
  ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ R → q.natAbs ≤ R →
    δ < |(p:ℝ)*x+(q:ℝ)*v|

variable {A I : Type*} [MeasurableSpace A] [Fintype I] {b : Rows I A}

def free_windows (b : Rows I A) (O : Set ℕ) (z : Physical A)
    (I₀ D a C B : ℝ) (k : ℕ) :=
  ∃ N : ℕ, ∀ t j : ℕ, N ≤ j → j < t → C*log t ≤ ((window O j t).card:ℝ) →
    ∀ s : Finset ℕ, window O j t ⊆ s → ∀ Z : ℕ → ℝ,
    (∀ i ∈ s, 0 < b.ratio (Z i) (z.2 i)) →
    credible O I₀ D j s (scores b z s Z) →
    ∀ v : ℝ, apart a (exp z.1.2) v →
    (∀ i ∈ window O j t, Z i = v*exp (total z.1.1 i)) →
    free (exp z.1.2) v (tolerance (total z.1.1) B t) (t^k)

theorem free_of_separated {O : Set ℕ} {z : Physical A}
    {I₀ D a C L χ ε K H : ℝ} {k : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1/2) (hL : 0 < L)
    (hk : 0 < K) (he : 0 < ε) (hh : 2*ε < χ)
    (hg : goodPath H z.1.1) (hr : regular (total z.1.1) χ ε K)
    (h : separated b O z I₀ D a (1-a) C L k) :
    free_windows b O z I₀ D a C (K+(2*k+3:ℕ)+1) k := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((shadow hg (by linarith : ε ≤ χ) hr hL k).and
    (small_tolerance hk he hh (by positivity : 0 < K+(2*k+3:ℕ)+1) hr ha z.1.2))
  refine ⟨max N M,?_⟩
  intro t j hj ht hc s hs Z hZ htest v hv hmatch p q hpq hp hq
  by_contra! hfail
  obtain ⟨hsh,htol⟩ := hM t (by omega)
  have hx := exp_pos z.1.2
  obtain ⟨hp',hq',h'⟩ := reduce_integer
    (htol.trans_le (mul_le_of_le_one_left hx.le (by linarith)))
    (htol.trans_le ((show a*exp z.1.2 ≤ 2*a*exp z.1.2 by nlinarith).trans hv.1))
    (exp_pos _).le hpq hfail
  obtain ⟨hl,hu⟩ := speed_bounds ha ha' hx hv (h'.trans htol.le)
  obtain ⟨i,hi,hi'⟩ := hN t j (by omega) ht hc s hs Z hZ htest _
    (ratio_mem hp' hq' hp hq hl hu)
  rw [hmatch i hi] at hi'
  exact (not_lt_of_ge (hsh i (mem_Ioc.mp (mem_filter.mp hi).1).2 _ _ _ h')) hi'

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer

def margin (n : ℕ) := 1/((n:ℝ)+2)

set_option maxHeartbeats 1400000 in
include l in
theorem short_relations (hq : ∀ j ∈ O, q j = b.ref)
    {W : ℝ} (hw : ∀ᵐ w ∂μ₀, -W ≤ w) (hpos : 0 < ∫ t, log t ∂m)
    {m₀ : ℝ} (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hn : ¬ ∃ q, ∀ x, b.row x = q) :
    ∃ (D : ℝ) (B : ℕ → ℝ) (C : ℕ → ℕ → ℝ),
      0 < D ∧ (∀ k, 0 < B k) ∧ (∀ k n, 0 < C k n) ∧
      ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq,
        passes b z (credible O m₀ D) ∧
        ∀ k n : ℕ, free_windows b O z m₀ D (margin n) (C k n) (B k) k := by
  obtain ⟨D,hD,hp⟩ := actual_passes b O μ₀ l hq hw hpos hinfo
  have ha (n : ℕ) : 0 < margin n := by unfold margin; positivity
  have ha' (n : ℕ) : margin n ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by simp)
  have he (k n : ℕ) := separation b O μ₀ l hq hn hpos (ha n)
    (show 1-margin n < 1 by linarith [ha n]) hD k hp
  choose C hC h using he
  let χ := ∫ t, log t ∂m
  have he' : 0 < χ/4 := div_pos hpos (by norm_num)
  obtain ⟨K,hK,hr⟩ := regular_ae l he' (show χ = ∫ t, log t ∂m from rfl)
  refine ⟨D,fun k => K+(2*k+3:ℕ)+1,C,hD,fun k => by positivity,hC,?_⟩
  filter_upwards [hp,(b.scales O q hq (fun _ => m) μ₀).quasiMeasurePreserving.ae hr,
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (h k))] with z hz hg hs
  refine ⟨hz,fun k n => ?_⟩
  exact free_of_separated (ha n) (ha' n) (positive_cutScale l) hK he' (by linarith : 2*(χ/4) < χ)
    hg.1 hg.2 (hs k n)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def cuts (r : Resets) (n : ℕ) (c : Candidate Code) : Finset ℕ :=
  {trimStart (r.s c.1.1.1) (2^n), c.1.1.2.1} ∪
    c.1.2.toFinset.biUnion fun a => {trimStart (r.s a.1) (lastDate r a.1), a.2.1}

theorem cuts_card (r : Resets) (n : ℕ) (c : Candidate Code) :
    (cuts r n c).card ≤ 2*(c.1.2.length+1) := by
  have two (i j : ℕ) : ({i,j} : Finset ℕ).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  unfold cuts
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (two _ _) (card_biUnion_le.trans
    (sum_le_sum (g:=fun _ => 2) (fun _ _ => two _ _)))).trans ?_
  rw [sum_const,smul_eq_mul]
  have := List.toFinset_card_le (l:=c.1.2)
  omega

def unbroken (F : Finset ℕ) (j t : ℕ) := ∀ u ∈ F, u ≤ j ∨ t ≤ u

theorem dates_equiv {F : Finset ℕ} {O : Set ℕ} {m s b t j i h : ℕ}
    (h₁ : trimStart s b ∈ F) (h₂ : t ∈ F) (hu : unbroken F j i)
    (hi : i ∈ O) (hh : h ∈ window O j i) :
    h ∈ Observer.dates O m s b t ↔ i ∈ Observer.dates O m s b t := by
  obtain ⟨hhi,hO⟩ := mem_filter.mp hh
  obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hhi
  have h₅ := hu _ h₁
  have h₆ := hu _ h₂
  unfold Observer.dates
  split
  · simp only [mem_filter,mem_Ioc,hO,hi,and_true]
    omega
  simp

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {r : Resets} {O : Set ℕ} {m n i j : ℕ} {c : Candidate Code}

theorem one_piece (B : Budget) (hu : unbroken (cuts r n c) j i)
    (hi : i ∈ selected r O m n c) :
    window O j i ⊆ selected r O m n c ∧
      ∀ h ∈ window O j i, decode B n r O m c h = decode B n r O m c i := by
  have ho := (used_valid hi).2
  have ht (h : ℕ) (hh : h ∈ window O j i) :=
    dates_equiv (m:=m) (s:=r.s c.1.1.1) (b:=2^n) (t:=c.1.1.2.1)
      (by simp [cuts]) (by simp [cuts]) hu ho hh
  have hb (h : ℕ) (hh : h ∈ window O j i) (a : Observer.Record) (ha : a ∈ c.1.2) :
      before r O m h a ↔ before r O m i a := by
    apply dates_equiv _ _ hu ho hh
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,by simp⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,by simp⟩)
  constructor
  · intro h hh
    rcases mem_union.mp hi with ht'|hb'
    · exact mem_union_left _ ((ht h hh).mpr ht')
    obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hb'
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,(hb h hh a (List.mem_toFinset.mp ha)).mpr ha'⟩)
  intro h hh
  have he : (fun a => a ∈ c.1.2 ∧ before r O m h a) =
      (fun a => a ∈ c.1.2 ∧ before r O m i a) := by
    funext a
    apply propext
    exact and_congr_right (hb h hh a)
  simp only [decode,ht h hh,he]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def floorCut (F : Finset ℕ) (m i : ℕ) :=
  (insert m (F.filter (· < i))).max' (by simp)

theorem floor_spec (F : Finset ℕ) {m i : ℕ} (hm : m < i) :
    m ≤ floorCut F m i ∧ floorCut F m i < i ∧
    floorCut F m i ∈ insert m F ∧ unbroken F (floorCut F m i) i := by
  have h : floorCut F m i ∈ insert m (F.filter (· < i)) := max'_mem _ _
  refine ⟨le_max' _ _ (mem_insert_self _ _),?_,?_,?_⟩
  · rcases mem_insert.mp h with h'|h'
    · exact h'.trans_lt hm
    exact (mem_filter.mp h').2
  · exact insert_subset_insert m (filter_subset _ _) h
  intro u hu
  by_cases hi : u < i
  · exact Or.inl (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hu,hi⟩)))
  exact Or.inr (not_lt.mp hi)

def retained (O : Set ℕ) (F : Finset ℕ) (m h : ℕ) (s : Finset ℕ) :=
  s.filter fun i => m < i ∧ h ≤ (window O (floorCut F m i) (i-h)).card

theorem window_mono (O : Set ℕ) {j t u : ℕ} (h : t ≤ u) :
    window O j t ⊆ window O j u := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h₁).1,(mem_Ioc.mp h₁).2.trans h⟩,h₂⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem small_piece (O : Set ℕ) (s : Finset ℕ) (j h : ℕ)
    (hs : ∀ i ∈ s, i ∈ O ∧ j < i ∧ (window O j (i-h)).card < h) :
    s.card ≤ 2*h := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  let t := s.max' he
  have ht : t ∈ s := max'_mem _ _
  have hsub : s ⊆ window O j (t-h) ∪ Ioc (t-h) t := by
    intro i hi
    obtain ⟨ho,hj,_⟩ := hs i hi
    by_cases hu : i ≤ t-h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hj,hu⟩,ho⟩)
    exact mem_union_right _ (mem_Ioc.mpr ⟨not_le.mp hu,le_max' _ _ hi⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ioc]
  have := (hs t ht).2.2
  omega

theorem discard_bound (O : Set ℕ) (F : Finset ℕ) (m h : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, m ≤ i ∧ i ∈ O) :
    (s \ retained O F m h s).card ≤ 1+(F.card+1)*(2*h) := by
  let E := fun j => s.filter fun i => j < i ∧ (window O j (i-h)).card < h
  have he (j : ℕ) : (E j).card ≤ 2*h := by
    apply small_piece O _ j
    intro i hi
    obtain ⟨hi',hj⟩ := mem_filter.mp hi
    exact ⟨(hs i hi').2,hj⟩
  have ha : s \ retained O F m h s ⊆ insert m ((insert m F).biUnion E) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    by_cases hm : m < i
    · have hf := floor_spec F hm
      have hn : (window O (floorCut F m i) (i-h)).card < h :=
        lt_of_not_ge fun h' => h₂ (mem_filter.mpr ⟨h₁,hm,h'⟩)
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨_,hf.2.2.1,mem_filter.mpr ⟨h₁,hf.2.1,hn⟩⟩)
    exact mem_insert.mpr (Or.inl (le_antisymm (not_lt.mp hm) (hs i h₁).1))
  refine (card_le_card ha).trans ((card_insert_le _ _).trans ?_)
  rw [Nat.add_comm 1]
  refine Nat.add_le_add ?_ (le_refl _)
  refine card_biUnion_le.trans ((sum_le_sum (fun j _ => he j)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_insert_le _ _)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem retained_free {A I : Type*} [MeasurableSpace A] [Fintype I] {b : Rows I A}
    {O : Set ℕ} {z : Physical A} {I₀ D a C R : ℝ} {k : ℕ}
    (hf : free_windows b O z I₀ D a C R k) (r : Resets) (B : Budget) :
    ∀ᶠ m : ℕ in atTop, ∀ (n h : ℕ) (c : Candidate Code),
    let s := selected r O m n c
    let Z := predict r B O m (total z.1.1) n c
    (∀ i ∈ s, 0 < b.ratio (Z i) (z.2 i)) →
    credible O I₀ D m s (scores b z s Z) →
    ∀ i ∈ retained O (cuts r n c) m h s, 0 < h → C*log (↑(i-h) : ℝ) ≤ h →
    let v := exp (decode B n r O m c i)
    apart a (exp z.1.2) v → h ≤ i-h ∧
      free (exp z.1.2) v (tolerance (total z.1.1) R (i-h)) ((i-h)^k) := by
  obtain ⟨N,hN⟩ := hf
  filter_upwards [eventually_ge_atTop N] with m hm n h c
  intro s Z hp ht i hi hh hC v hv
  obtain ⟨hi',hm',hc⟩ := mem_filter.mp hi
  let j := floorCut (cuts r n c) m i
  obtain ⟨hj,_,_,hu⟩ := floor_spec (cuts r n c) hm'
  have ha : h ≤ i-h-j := by
    rw [← Nat.card_Ioc]
    exact hc.trans (card_filter_le _ _)
  obtain ⟨hs,he⟩ := one_piece B hu hi'
  have hw := window_mono O (j:=j) (Nat.sub_le i h)
  refine ⟨by omega,hN (i-h) j (hm.trans hj) (by omega)
    (hC.trans (Nat.cast_le.mpr hc)) s (hw.trans hs) Z hp ?_ v hv ?_⟩
  · intro t ht'
    exact ht t (hj.trans ht')
  intro u hu'
  unfold Z predict v
  rw [he u (hw hu'),exp_add,mul_comm]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem amplify {S : ℕ → ℝ} {χ K R : ℝ} (hχ : 0 < χ) (hK : 0 < K)
    (hR : 0 < R) (hr : regular S χ (χ/4) K) (L : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ h : ℕ, 4 ≤ h → h ≤ i-h →
      (K+R+L)*log i ≤ χ/4*h →
      (i:ℝ)^L ≤ exp (S (i-2)) * tolerance S R (i-h) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop (N+2)] with i hi h hh hu hc
  have ht : (0:ℝ) < ↑(i-h) := by exact_mod_cast (show 0 < i-h by omega)
  have hi' : (0:ℝ) < ↑(i-2) := by exact_mod_cast (show 0 < i-2 by omega)
  have ha : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hd := (abs_le.mp (hN (i-2) (by omega) (i-h) (by omega))).1
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log ht (Nat.cast_le.mpr (Nat.sub_le i h))) hR.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log hi' (Nat.cast_le.mpr (Nat.sub_le i 2))) hK.le
  have ht' : (h:ℝ) ≤ 2*((↑(i-2):ℝ)-↑(i-h)) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    linarith [show (4:ℝ) ≤ h by exact_mod_cast hh]
  rw [tolerance,← exp_add,← exp_log (by positivity : 0 < (i:ℝ)^L),exp_le_exp,log_pow]
  linarith only [hd,h₁,h₂,hc,mul_le_mul_of_nonneg_left ht' hχ.le,
    mul_nonneg hχ.le (Nat.cast_nonneg h)]

theorem amplify_free {S : ℕ → ℝ} {R x v : ℝ} {L i h k D : ℕ}
    (hf : free x v (tolerance S R (i-h)) ((i-h)^k))
    (ha : (i:ℝ)^L ≤ exp (S (i-2)) * tolerance S R (i-h))
    (hd : D ≤ (i-h)^k) :
    ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ D → q.natAbs ≤ D →
      (i:ℝ)^L < exp (S (i-2)) * |(p:ℝ)*x+(q:ℝ)*v| := by
  intro p q hn hp hq
  exact ha.trans_lt (mul_lt_mul_of_pos_left (hf p q hn (hp.trans hd) (hq.trans hd)) (exp_pos _))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {r : Resets} {B : Budget} {O : Set ℕ} {m n i : ℕ} {c : Candidate Code}

theorem code_bounds (hc : c ∈ candidates (grid r B) n) :
    c.1.2.length ≤ B.J*(n+1) ∧
    ∀ i ∈ selected r O m n c, i < (B.H+1)*2^n := by
  have hmem : c.1 ∈ codes B.H B.J n := (mem_sigma.mp hc).1
  obtain ⟨he,hl⟩ := mem_product.mp hmem
  obtain ⟨hL,hD⟩ := (words_iff _ _ _).mp hl
  have hbound (a : Observer.Record) (ha : a ∈ alphabet B.H n) :
      a.2.1 < (B.H+1)*2^n := mem_range.mp (mem_product.mp (mem_product.mp ha).2).1
  refine ⟨hL,?_⟩
  intro j hj
  rcases mem_union.mp hj with h|h
  · exact lt_of_le_of_lt (dates_valid h).2.2.2.1 (hbound _ he)
  obtain ⟨a,ha,h'⟩ := mem_biUnion.mp h
  exact lt_of_le_of_lt (dates_valid h').2.2.2.1 (hbound _ (hD a (List.mem_toFinset.mp ha)))

def kept (r : Resets) (O : Set ℕ) (m n h : ℕ) (c : Candidate Code) :=
  retained O (cuts r n c) m h (selected r O m n c)

theorem lost_dates (hc : c ∈ candidates (grid r B) n) (h : ℕ) :
    (selected r O m n c \ kept r O m n h c).card ≤
      1+(2*(B.J*(n+1)+1)+1)*(2*h) := by
  refine (discard_bound O _ m h _ (fun _ hi => used_valid hi)).trans ?_
  have := (code_bounds (m:=m) (O:=O) hc).1
  have := cuts_card r n c
  exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def buffer (n : ℕ) := ⌈((2:ℝ)^n)^(1/8:ℝ)⌉₊

theorem buffer_pow (n : ℕ) : 2^n ≤ (buffer n)^8 := by
  have h : ((2:ℝ)^n)^(1/8:ℝ) ≤ buffer n := Nat.le_ceil _
  have hp := pow_le_pow_left₀ (by positivity) h 8
  rw [← Real.rpow_mul_natCast (by positivity),show 1/8*(↑(8:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at hp
  exact_mod_cast hp

theorem buffer_large : Tendsto buffer atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (eventually_ge_atTop (N^8))] with n hn
  by_contra! h
  exact not_lt_of_ge (hn.trans (buffer_pow n)) (Nat.pow_lt_pow_left h (by decide))

theorem buffer_log {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 0 < i → i ≤ (H+1)*2^n →
      C*log i ≤ ε*buffer n := by
  filter_upwards [buffer_large.eventually (log_small (by positivity : 0 < 9*C) he),
    buffer_large.eventually (eventually_ge_atTop (H+1))] with n hn hh i hi hi'
  have h : i ≤ (buffer n)^9 := hi'.trans (by
    rw [pow_succ']
    exact Nat.mul_le_mul hh (buffer_pow n))
  have hl := log_le_log (by exact_mod_cast hi : (0:ℝ) < i) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow] at hl
  push_cast at hl
  linarith only [hn,mul_le_mul_of_nonneg_left hl hc.le]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def high (S : ℕ → ℝ) (x v : ℝ) (i n d L : ℕ) :=
  ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ (2^n)^d → q.natAbs ≤ (2^n)^d →
    ((2:ℝ)^n)^L < exp (S (i-2)) * |(p:ℝ)*x+(q:ℝ)*v|

variable {A I : Type*} [MeasurableSpace A] [Fintype I] {b : Rows I A}
    {O : Set ℕ} {z : Physical A} {I₀ D a C R K χ : ℝ}

set_option maxHeartbeats 950000 in
theorem high_modes (r : Resets) (B : Budget) (d L : ℕ)
    (hf : free_windows b O z I₀ D a C R (8*d)) (hC : 0 < C)
    (hχ : 0 < χ) (hK : 0 < K) (hR : 0 < R)
    (hr : regular (total z.1.1) χ (χ/4) K) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ c ∈ candidates (grid r B) n,
    let s := selected r O m n c
    let Z := predict r B O m (total z.1.1) n c
    (∀ i ∈ s, 0 < b.ratio (Z i) (z.2 i)) →
    credible O I₀ D m s (scores b z s Z) →
    ∀ i ∈ kept r O m n (buffer n) c,
    let v := exp (decode B n r O m c i)
    apart a (exp z.1.2) v → high (total z.1.1) (exp z.1.2) v i n d L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (amplify hχ hK hR hr (8*L))
  filter_upwards [retained_free hf r B,eventually_ge_atTop N] with m hm hm'
  filter_upwards [buffer_log hC zero_lt_one B.H,buffer_large.eventually (eventually_ge_atTop 4),
    buffer_log (by positivity : 0 < K+R+(↑(8*L):ℝ)) (by positivity : 0 < χ/4) B.H]
    with n hn hh hb c hc
  intro s Z hp ht i hi v hv
  obtain ⟨hi',hi₀,hcard⟩ := mem_filter.mp hi
  have hi₁ := (code_bounds hc).2 i hi'
  have hi₂ : buffer n ≤ i-buffer n := by
    have ht' := hcard.trans (card_filter_le _ _)
    rw [Nat.card_Ioc] at ht'
    omega
  have hlog := hn (i-buffer n) (by omega) (by omega)
  rw [one_mul] at hlog
  have hfree := (hm n (buffer n) c hp ht i hi (by omega) hlog hv).2
  have ha := hN i (by omega) (buffer n) hh hi₂ (hb i (by omega) hi₁.le)
  have hpow : 2^n ≤ (i-buffer n)^8 :=
    (buffer_pow n).trans (Nat.pow_le_pow_left hi₂ _)
  have hpow' : ((2:ℝ)^n)^L ≤ (i:ℝ)^(8*L) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (hpow.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) L
  have hcut : (2^n)^d ≤ (i-buffer n)^(8*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hpow _
  intro p q hpq hp' hq'
  exact hpow'.trans_lt (amplify_free hfree ha hcut p q hpq hp' hq')

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {s : Finset ℕ}
    {G : ℕ → Scales → ℝ} {M : ℝ}

def adapted (G : ℕ → Scales → ℝ) (M : ℝ) (s : Finset ℕ) :=
  ∀ j ∈ s, Measurable (G j) ∧ (∀ x, 0 ≤ G j x ∧ G j x ≤ M) ∧
    ∀ k > j, ∀ x u, G j (Function.update x k u) = G j x

def average (m : Measure ℝ) (k : ℕ) (f : Scales → ℝ) (x : Scales) :=
  ∫ u, f (Function.update x k u) ∂m

theorem average_meas (m : Measure ℝ) [IsProbabilityMeasure m] {f : Scales → ℝ}
    (hf : Measurable f) (k : ℕ) : Measurable (average m k f) := by
  have h := hf.comp (resample_letter (fun _ => m) k).measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem many_int (m : Measure ℝ) [IsProbabilityMeasure m] (h : adapted G M s) :
    Integrable (many G s) (Measure.infinitePi (fun _ => m)) := by
  have ha : Measurable (many G s) := measurable_fun_prod _ (fun j hj => (h j hj).1)
  refine Integrable.mono' (integrable_const (M^s.card)) ha.aestronglyMeasurable ?_
  filter_upwards with x
  rw [many,Real.norm_eq_abs,abs_of_nonneg (prod_nonneg
    (fun j hj => ((h j hj).2.1 x).1) : 0 ≤ many G s x)]
  simpa only [prod_const] using Finset.prod_le_prod₀ (g:=fun _ => M) (fun j hj => ((h j hj).2.1 x).1)
    (fun j hj => ((h j hj).2.1 x).2)

theorem resample_mul {k : ℕ} {f g : Scales → ℝ}
    (hi : Integrable (fun x => f x*g x) (Measure.infinitePi (fun _ : ℕ => m)))
    (hp : ∀ x u, f (Function.update x k u) = f x) :
    (∫ x, f x*g x ∂Measure.infinitePi (fun _ => m)) =
      ∫ x, f x*average m k g x ∂Measure.infinitePi (fun _ => m) := by
  obtain ⟨_,he⟩ := resample_integral (fun _ => m) k hi
  simpa only [hp,integral_const_mul,average] using he

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {s : Finset ℕ}
    {G : ℕ → Scales → ℝ} {M : ℝ}

theorem adapt_subset {s' : Finset ℕ} (h : adapted G M s) (hs : s' ⊆ s) :
    adapted G M s' := fun i hi => h i (hs hi)

theorem many_nn (h : adapted G M s) (x : Scales) : 0 ≤ many G s x :=
  prod_nonneg fun j hj => ((h j hj).2.1 x).1

theorem many_past (h : adapted G M s) {k : ℕ} (hlt : ∀ j ∈ s, j < k) (x : Scales) (u : ℝ) :
    many G s (Function.update x k u) = many G s x :=
  prod_congr rfl fun j hj => (h j hj).2.2 k (hlt j hj) x u

theorem many_drop (h : adapted G M s) (hM : 1 ≤ M) (k : ℕ) (x : Scales) :
    many G s x ≤ many G (s.erase k) x * M := by
  by_cases hk : k ∈ s
  · have hh := adapt_subset h (erase_subset k s)
    have eq : many G s x = many G (s.erase k) x * G k x :=
      (prod_erase_mul _ _ hk).symm
    exact eq.le.trans (mul_le_mul_of_nonneg_left ((h k hk).2.1 x).2 (many_nn hh x))
  rw [erase_eq_of_notMem hk]
  exact le_mul_of_one_le_right (many_nn h x) hM

def excess (m : Measure ℝ) (k : ℕ) (g : Scales → ℝ) (x : Scales) :=
  max 0 (average m k g x - 1)

theorem average_bound (m : Measure ℝ) [IsProbabilityMeasure m]
    {g : Scales → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M) (k : ℕ) (x : Scales) :
    0 ≤ average m k g x ∧ average m k g x ≤ M := by
  refine ⟨integral_nonneg fun u => (hg _).1,?_⟩
  unfold average
  refine (le_abs_self _).trans ?_
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=m) (f:=fun u => g (Function.update x k u))
    (C:=M) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hg _).1]
      exact (hg _).2)

theorem excess_bound (m : Measure ℝ) [IsProbabilityMeasure m] {g : Scales → ℝ}
    (hM : 1 ≤ M) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M) (k : ℕ) (x : Scales) :
    0 ≤ excess m k g x ∧ excess m k g x ≤ M := by
  refine ⟨le_max_left _ _,max_le (by linarith) ?_⟩
  exact (sub_le_self _ zero_le_one).trans (average_bound m hg k x).2

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {s : Finset ℕ}
    {G : ℕ → Scales → ℝ} {M : ℝ}

theorem many_weight (m : Measure ℝ) [IsProbabilityMeasure m]
    (hs : adapted G M s) {g : Scales → ℝ} (hg : Measurable g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    Integrable (fun x => many G s x*g x) (Measure.infinitePi (fun _ => m)) := by
  apply (many_int m hs).mul_bdd (c:=M) hg.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
  exact (hb _).2

theorem many_reweight (hs : adapted G M s) {g : Scales → ℝ} (hg : Measurable g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ M) {k : ℕ} (hk : ∀ j ∈ s, j < k) :
    (∫ x, many G s x*g x ∂Measure.infinitePi (fun _ => m)) =
      ∫ x, many G s x*average m k g x ∂Measure.infinitePi (fun _ => m) :=
  resample_mul (many_weight m hs hg hb) (many_past hs hk)

theorem many_err (hs : adapted G M s) {g : Scales → ℝ} (hg : Measurable g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ M) {k : ℕ} (hk : ∀ j ∈ s, j ≤ k)
    (hM : 1 ≤ M) {δ : ℝ} (he : ∀ x, average m k g x ≤ δ) :
    (∫ x, many G s x*g x ∂Measure.infinitePi (fun _ => m)) ≤
      (∫ x, many G (s.erase k) x ∂Measure.infinitePi (fun _ => m)) * δ * M := by
  have ha := adapt_subset hs (erase_subset k s)
  have hl (j : ℕ) (hj : j ∈ s.erase k) : j < k :=
    lt_of_le_of_ne (hk j (mem_erase.mp hj).2) (mem_erase.mp hj).1
  apply le_trans (integral_mono (many_weight m hs hg hb) ((many_weight m ha hg hb).mul_const M) ?_)
  · rw [integral_mul_const,many_reweight ha hg hb hl]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hM)
    rw [← integral_mul_const]
    exact integral_mono (many_weight m ha (average_meas m hg k) (average_bound m hb k))
      ((many_int m ha).mul_const δ) fun x => mul_le_mul_of_nonneg_left (he x) (many_nn ha x)
  intro x
  change many G s x * g x ≤ many G (s.erase k) x * g x * M
  rw [mul_right_comm _ (g x) M]
  exact mul_le_mul_of_nonneg_right (many_drop hs hM k x) (hb x).1

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {s : Finset ℕ}
    {G : ℕ → Scales → ℝ} {M : ℝ}

theorem two_date_step {k : ℕ} (_hk : 0 < k) (h : adapted G M (insert k s))
    (hlt : ∀ j ∈ s, j < k) (hM : 1 ≤ M) {δ : ℝ}
    (he : ∀ x, average m (k-1) (excess m k (G k)) x ≤ δ) :
    (∫ x, many G (insert k s) x ∂Measure.infinitePi (fun _ => m)) ≤
      (∫ x, many G s x ∂Measure.infinitePi (fun _ => m)) +
      (∫ x, many G (s.erase (k-1)) x ∂Measure.infinitePi (fun _ => m))*δ*M := by
  have hs := adapt_subset h (subset_insert k s)
  obtain ⟨hg,hb,_⟩ := h k (mem_insert_self _ _)
  have hem : Measurable (excess m k (G k)) :=
    measurable_const.max ((average_meas m hg k).sub_const _)
  have heb := excess_bound m hM hb k
  have hr := many_err hs hem heb (fun j hj => Nat.le_sub_one_of_lt (hlt j hj)) hM he
  have heq (x : Scales) : many G (insert k s) x = many G s x * G k x := by
    rw [many,prod_insert (show k ∉ s from fun hk' => (hlt k hk').false),mul_comm]
    rfl
  simp only [heq]
  rw [many_reweight hs hg hb hlt]
  refine le_trans ?_ (add_le_add (le_refl _) hr)
  rw [← integral_add (many_int m hs) (many_weight m hs hem heb)]
  refine integral_mono (many_weight m hs (average_meas m hg k) (average_bound m hb k))
    ((many_int m hs).add (many_weight m hs hem heb)) ?_
  intro x
  change many G s x * average m k (G k) x ≤ many G s x + many G s x * excess m k (G k) x
  rw [← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (many_nn hs x)
  unfold excess
  linarith only [le_max_right 0 (average m k (G k) x - 1)]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {s : Finset ℕ}
    {G : ℕ → Scales → ℝ} {M : ℝ}


theorem two_date_product (h : adapted G M s) (hM : 1 ≤ M) {δ : ℝ} (hd : 0 ≤ δ)
    (hp : ∀ k ∈ s, 0 < k)
    (he : ∀ k ∈ s, ∀ x, average m (k-1) (excess m k (G k)) x ≤ δ) :
    (∫ x, many G s x ∂Measure.infinitePi (fun _ => m)) ≤ (1+δ*M)^s.card := by
  have hM' := zero_le_one.trans hM
  have ha : 1 ≤ 1+δ*M := le_add_of_nonneg_right (mul_nonneg hd hM')
  suffices ∀ n : ℕ, ∀ t ⊆ s, t.card ≤ n →
      (∫ x, many G t x ∂Measure.infinitePi (fun _ => m)) ≤ (1+δ*M)^n from
    this _ _ (Subset.refl _) le_rfl
  intro n
  induction n with
  | zero =>
    intro t _ ht
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
    simp [many]
  | succ n ih =>
    intro t hts ht
    rcases t.eq_empty_or_nonempty with h₀|h₀
    · rw [h₀]
      simpa [many] using one_le_pow₀ ha (n:=n+1)
    let k := t.max' h₀
    have hk : k ∈ t := max'_mem _ _
    have hl (j : ℕ) (hj : j ∈ t.erase k) : j < k :=
      lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1
    have ht' : (t.erase k).card ≤ n := by rw [card_erase_of_mem hk]; omega
    have hsub := (erase_subset k t).trans hts
    have ha₁ := ih _ hsub ht'
    have ha₂ := ih _ ((erase_subset (k-1) _).trans hsub)
      ((card_le_card (erase_subset _ _)).trans ht')
    have hs : insert k (t.erase k) ⊆ s := by rwa [insert_erase hk]
    have hstep := two_date_step (hp k (hts hk)) (adapt_subset h hs) hl hM (he k (hts hk))
    rw [insert_erase hk] at hstep
    refine hstep.trans ((add_le_add ha₁ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha₂ hd) hM')).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def band (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)) n

theorem band_succ (n : ℕ) : band (n+1) =
    insert (↑(n+1:ℕ):ℤ) (insert (-(↑(n+1:ℕ):ℤ)) (band n)) := by
  ext i
  simp only [band,mem_Icc,mem_insert]
  omega

theorem band_bound {d : ℤ → ℂ} {C : ℝ}
    (hc : ∀ i : ℤ, i ≠ 0 → ‖d i‖ ≤ C/|(i:ℝ)|) {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, n ≤ m → (∑ i ∈ band m, ‖d i‖^2) + 2*C^2/m ≤
      (∑ i ∈ band n, ‖d i‖^2) + 2*C^2/n := by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := by exact_mod_cast (hn.trans_le hm)
    have hu : (↑(m+1:ℕ):ℤ) ∉ insert (-(↑(m+1:ℕ):ℤ)) (band m) := by
      simp only [mem_insert,band,mem_Icc];omega
    have hl : (-(↑(m+1:ℕ):ℤ)) ∉ band m := by simp [band]
    have h₁ := hc (↑(m+1:ℕ):ℤ) (by omega)
    have h₂ := hc (-(↑(m+1:ℕ):ℤ)) (by omega)
    rw [Int.cast_natCast,abs_of_pos (by positivity)] at h₁
    rw [Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_pos (by positivity)] at h₂
    have ha := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    have hs : 2*(C/(↑(m+1:ℕ):ℝ))^2 + 2*C^2/(↑(m+1:ℕ):ℝ) ≤ 2*C^2/m := by
      push_cast
      field_simp
      nlinarith only [sq_nonneg C]
    rw [band_succ,sum_insert hu,sum_insert hl]
    linarith only [ha,hb,hs,ih]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem tail_energy {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1)))
    {C : ℝ} (hc : ∀ i : ℤ, i ≠ 0 → ‖unitCoeff f i‖ ≤ C/|(i:ℝ)|)
    {n : ℕ} (hn : 0 < n) :
    (∫ x in (0:ℝ)..1, ‖wave (band n) (unitCoeff f) x - f x‖^2) ≤ 2*C^2/n := by
  rw [residual_energy _ hf,sub_le_iff_le_add']
  have hs : Tendsto (fun m => ∑ i ∈ band m, ‖unitCoeff f i‖^2)
      atTop (𝓝 (∫ x in (0:ℝ)..1, ‖f x‖^2)) :=
    (unit_parseval hf).comp integer_boxes
  apply le_of_tendsto hs
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*C^2/m)).trans (band_bound hc hn m hm)

theorem dilated_energy {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1)))
    (hp : Function.Periodic f 1) {D d : ℝ} (hD : 0 < D) (hd : 1 ≤ d) :
    (∫ y in Set.Ioc 0 D, ‖f (d*y)‖^2) ≤
      (D+1) * (∫ y in (0:ℝ)..1, ‖f y‖^2) := by
  have hd' := zero_lt_one.trans_le hd
  refine (periodic_dilation_bound hp hf hD hd' (Nat.le_ceil _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · rw [inv_mul_le_iff₀ hd']
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ d*D by positivity),hd]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} (l : BandLaw m)

theorem density_zero :
    m = (volume.restrict (Set.Ioc 0 l.d)).withDensity (fun x => ENNReal.ofReal (l.ρ x)) := by
  rw [← restrict_withDensity measurableSet_Ioc,← l.hm]
  have h : ∀ᵐ x ∂m, x ∈ Set.Ioc 0 l.d := l.support.mono fun _ h => ⟨l.ha.trans_le h.1,h.2⟩
  exact (Measure.restrict_eq_self_of_ae_mem h).symm

theorem square_density {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 l.d))) :
    Integrable (fun x => ‖f x‖^2) m ∧
    (∫ x, ‖f x‖^2 ∂m) ≤ l.M * (∫ x in Set.Ioc 0 l.d, ‖f x‖^2) := by
  have hfin : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 l.d), ENNReal.ofReal (l.ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have ht := hi.bdd_mul (c:=l.M) l.hr.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (l.hb x).1]; exact (l.hb x).2)
  refine (congrArg (fun ν : Measure ℝ => Integrable (fun x => ‖f x‖^2) ν ∧
    (∫ x, ‖f x‖^2 ∂ν) ≤ l.M * (∫ x in Set.Ioc 0 l.d, ‖f x‖^2)) (density_zero l)).mpr ?_
  rw [integrable_withDensity_iff_integrable_smul' l.hr.ennreal_ofReal hfin,
    integral_withDensity_eq_integral_toReal_smul l.hr.ennreal_ofReal hfin]
  simp only [ENNReal.toReal_ofReal (l.hb _).1,smul_eq_mul]
  rw [← integral_const_mul]
  exact ⟨ht,integral_mono ht (hi.const_mul l.M) fun x =>
    mul_le_mul_of_nonneg_right (l.hb x).2 (sq_nonneg _)⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem complex_young (x y : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖x*y‖ ≤ s*‖x‖^2 + ‖y‖^2/s := by
  rw [norm_mul,← sub_le_iff_le_add',le_div_iff₀ hs]
  nlinarith only [sq_nonneg (s*‖x‖-‖y‖),mul_nonneg (mul_nonneg hs.le
    (norm_nonneg x)) (norm_nonneg y)]

def energy (m : Measure ℝ) (g : ℝ → ℂ) := ∫ x, ‖g x‖^2 ∂m

theorem young_pair {m : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) {s : ℝ} (hs : 0 < s) :
    ‖∫ x, f x*g x ∂m‖ ≤ s*energy m f + energy m g/s := by
  have h₁ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hi := (h₁.const_mul s).add (h₂.div_const s)
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => complex_young _ _ hs)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul s) (h₂.div_const s),integral_const_mul,integral_div]
  exact le_rfl

theorem young_change {m : Measure ℝ} {f g p q : ℝ → ℂ}
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) (hp : MemLp p 2 m) (hq : MemLp q 2 m)
    {s : ℝ} (hs : 0 < s) :
    ‖(∫ x, p x*q x ∂m)-(∫ x, f x*g x ∂m)‖ ≤
      (s*energy m (p-f)+energy m q/s) + (s*energy m (q-g)+energy m f/s) := by
  have hi : Integrable (fun x => p x*q x) m := hp.integrable_mul hq
  have hj : Integrable (fun x => f x*g x) m := hf.integrable_mul hg
  rw [← integral_sub hi hj]
  have he (x : ℝ) : p x*q x-f x*g x = (p-f) x*q x+(q-g) x*f x := by
    simp only [Pi.sub_apply];ring
  simp_rw [he]
  have hl : Integrable (fun x => (p-f) x*q x) m := (hp.sub hf).integrable_mul hq
  have hr : Integrable (fun x => (q-g) x*f x) m := (hq.sub hg).integrable_mul hf
  rw [integral_add hl hr]
  exact (norm_add_le _ _).trans (add_le_add (young_pair (hp.sub hf) hq hs)
    (young_pair (hq.sub hg) hf hs))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def unitEnergy (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖^2

theorem project_energy (S : Finset ℤ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1))) :
    unitEnergy (wave S (unitCoeff f)) ≤ unitEnergy f := by
  unfold unitEnergy
  apply hasSum_le _ (unit_parseval (wave_L2 S _)) (unit_parseval hf)
  intro i
  rw [wave_coeff]
  split
  · exact le_rfl
  simp

variable {m : Measure ℝ} (l : BandLaw m)

def loadFactor := l.M * (l.d+1)

theorem factor_nn : 0 ≤ loadFactor l :=
  mul_nonneg l.height (add_nonneg (l.ha.trans_le l.had).le zero_le_one)

theorem dilation_bound {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1)))
    (hm : Measurable f) (hp : Function.Periodic f 1) {d : ℝ} (hd : 1 ≤ d) :
    MemLp (fun y => f (d*y)) 2 m ∧
    energy m (fun y => f (d*y)) ≤ loadFactor l * unitEnergy f := by
  have hD := l.ha.trans_le l.had
  have hg := periodic_dilation_memLp hp hf hD (zero_lt_one.trans_le hd)
  obtain ⟨hi,he⟩ := square_density l hg
  have ha : Measurable fun y => f (d*y) := hm.comp (measurable_const.mul measurable_id)
  refine ⟨(memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr hi,he.trans ?_⟩
  rw [loadFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dilated_energy hf hp hD hd) l.height

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} (l : BandLaw m)

def pairAvg (m : Measure ℝ) (f : ℝ → ℂ) (a b : ℝ) := ∫ y, f (a*y)*f (b*y) ∂m

def partialWave (f : ℝ → ℂ) (T : ℕ) := wave (band (T^4)) (unitCoeff f)

def pairCost (l : BandLaw m) (f : ℝ → ℂ) (C : ℝ) :=
  2*loadFactor l*(2*C^2 + unitEnergy f)

set_option maxHeartbeats 950000 in
theorem truncate_pair {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1)))
    (hm : Measurable f) (hp : Function.Periodic f 1)
    {C : ℝ} (hc : ∀ i : ℤ, i ≠ 0 → ‖unitCoeff f i‖ ≤ C/|(i:ℝ)|)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {T : ℕ} (hT : 0 < T) :
    ‖pairAvg m (partialWave f T) a b - pairAvg m f a b‖ ≤ pairCost l f C/(T:ℝ)^2 := by
  let p := partialWave f T
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hi : MemLp p 2 (volume.restrict (Set.Ioc 0 1)) := wave_L2 _ _
  have hpm : Measurable p := (wave_cont _ _).measurable
  have hpp : Function.Periodic p 1 := wave_periodic _ _
  have tail (d : ℝ) (hd : 1 ≤ d) :
      energy m ((fun y => p (d*y)) - (fun y => f (d*y))) ≤
        loadFactor l * (2*C^2/(T:ℝ)^4) := by
    have he := (dilation_bound l (hi.sub hf) (hpm.sub hm) (hpp.sub hp) hd).2
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (factor_nn l))
    rw [← Nat.cast_pow]
    exact tail_energy hf hc (by positivity)
  obtain ⟨hf₁,hf₂⟩ := dilation_bound l hf hm hp ha
  obtain ⟨hp₁,hp₂⟩ := dilation_bound l hi hpm hpp hb
  have hq := hp₂.trans (mul_le_mul_of_nonneg_left (project_energy _ hf) (factor_nn l))
  have hs : 0 < (T:ℝ)^2 := by positivity
  refine (young_change hf₁ (dilation_bound l hf hm hp hb).1
    (dilation_bound l hi hpm hpp ha).1 hp₁ hs).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (tail a ha) hs.le)
    (div_le_div_of_nonneg_right hq hs.le)) (add_le_add
    (mul_le_mul_of_nonneg_left (tail b hb) hs.le) (div_le_div_of_nonneg_right hf₂ hs.le))).trans ?_
  unfold pairCost
  exact le_of_eq (by field_simp;ring)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} (l : BandLaw m)

def char (m : Measure ℝ) (w : ℝ) := ∫ u, phase w u ∂m

def signal (l : BandLaw m) (u : ℝ) : ℂ := (l.ρ u : ℂ)

theorem signal_sq : MemLp (signal l) 2 (volume.restrict (Set.Ioc 0 l.d)) := by
  have hm : Measurable (signal l) := Complex.continuous_ofReal.measurable.comp l.hr
  refine MemLp.of_bound hm.aestronglyMeasurable l.M ?_
  filter_upwards with x
  rw [signal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (l.hb x).1]
  exact (l.hb x).2

theorem char_eq (w : ℝ) : char m w = bandTransform l.d (signal l) w := by
  have hfin : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 l.d), ENNReal.ofReal (l.ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold char bandTransform
  conv_lhs => rw [density_zero l,integral_withDensity_eq_integral_toReal_smul
    l.hr.ennreal_ofReal hfin]
  rw [intervalIntegral.integral_of_le (l.ha.trans_le l.had).le]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (l.hb _).1,Complex.real_smul,mul_comm,signal])

theorem char_cont (l : BandLaw m) : Continuous (char m) := by
  rw [funext (char_eq l)]
  exact continuous_band (l.ha.trans_le l.had) (signal_sq l)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} (l : BandLaw m)

def charCost (l : BandLaw m) := l.M * (∫ y in (0:ℝ)..l.d, ‖signal l y‖^2)

theorem char_cost_nn : 0 ≤ charCost l :=
  mul_nonneg l.height (intervalIntegral.integral_nonneg (l.ha.trans_le l.had).le fun _ _ =>
    sq_nonneg _)

theorem char_energy {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x => ‖char m (c*x)‖^2) m ∧
    (∫ x, ‖char m (c*x)‖^2 ∂m) ≤ charCost l / |c| := by
  have hd := l.ha.trans_le l.had
  have hm : Continuous fun x => char m (c*x) :=
    (char_cont l).comp (continuous_const.mul continuous_id)
  have hi : MemLp (fun x => char m (c*x)) 2 (volume.restrict (Set.Ioc 0 l.d)) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
      ((hm.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  obtain ⟨hu,he⟩ := square_density l hi
  refine ⟨hu,he.trans ?_⟩
  rw [← intervalIntegral.integral_of_le hd.le,funext (char_eq l)]
  refine (mul_le_mul_of_nonneg_left (scaled_band hd (signal_sq l) hd.le hc) l.height).trans ?_
  rw [charCost,div_eq_mul_inv,mul_assoc,mul_comm (∫ y in (0:ℝ)..l.d, ‖signal l y‖^2)]

variable [IsProbabilityMeasure m]

theorem char_first {c U : ℝ} (hU : 0 < U) (hc : U^2 ≤ |c|) :
    (∫ x, ‖char m (c*x)‖ ∂m) ≤ √(charCost l)/U := by
  have hp := (sq_pos_of_pos hU).trans_le hc
  obtain ⟨hi,he⟩ := char_energy l (abs_pos.mp hp)
  have hm : Measurable fun x => ‖char m (c*x)‖ :=
    ((char_cont l).measurable.comp (measurable_const.mul measurable_id)).norm
  have hs := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt (char_cost_nn l)]
  exact (sub_nonneg.mp ((variance_eq_sub hs) ▸ variance_nonneg _ _)).trans
    (he.trans (div_le_div_of_nonneg_left (char_cost_nn l) (sq_pos_of_pos hU) hc))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def freq (a b : ℝ) (z : ℤ × ℤ) := (z.1:ℝ)*a+(z.2:ℝ)*b

theorem wave_mul (S : Finset ℤ) (d : ℤ → ℂ) (a b u y : ℝ) :
    wave S d (a*u*y)*wave S d (b*u*y) =
      ∑ z ∈ S ×ˢ S, d z.1*d z.2*phase (freq a b z*u) y := by
  rw [sum_product,wave,wave,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  have he : phase (p:ℝ) (a*u*y) * phase (q:ℝ) (b*u*y) = phase (freq a b (p,q)*u) y := by
    unfold phase freq
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← he]
  ring

variable {m : Measure ℝ} [IsProbabilityMeasure m]

theorem phase_int (m : Measure ℝ) [IsProbabilityMeasure m] (c : ℝ) :
    Integrable (phase c) m := by
  have hm : Continuous (phase c) := by unfold phase; fun_prop
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun u => (phase_norm c u).le)

theorem pair_wave (m : Measure ℝ) [IsProbabilityMeasure m] (S : Finset ℤ)
    (d : ℤ → ℂ) (a b u : ℝ) :
    pairAvg m (wave S d) (a*u) (b*u) =
      ∑ z ∈ S ×ˢ S, d z.1*d z.2*char m (freq a b z*u) := by
  unfold pairAvg
  simp_rw [wave_mul]
  rw [integral_finsetSum _ (fun z _ => (phase_int m (freq a b z*u)).const_mul (d z.1*d z.2))]
  exact sum_congr rfl fun z _ => integral_const_mul _ _

theorem char_norm (m : Measure ℝ) [IsProbabilityMeasure m] (w : ℝ) :
    ‖char m w‖ ≤ 1 := by
  exact (norm_integral_le_integral_norm _).trans (by simp [phase_norm])

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def modes (m : Measure ℝ) (S : Finset ℤ) (d : ℤ → ℂ) (a b u : ℝ) :=
  ∑ z ∈ S ×ˢ S, ‖d z.1*d z.2‖*‖char m (freq a b z*u)‖

variable {m : Measure ℝ} [IsProbabilityMeasure m] (l : BandLaw m)

theorem modes_bound (S : Finset ℤ) (d : ℤ → ℂ) (a b u : ℝ) :
    ‖pairAvg m (wave S d) (a*u) (b*u)‖ ≤ modes m S d a b u := by
  rw [pair_wave]
  simpa only [modes,norm_mul] using norm_sum_le (S ×ˢ S)
    (fun z => d z.1*d z.2*char m (freq a b z*u))

include l in
theorem char_int (c : ℝ) : Integrable (fun x => ‖char m (c*x)‖) m :=
  (integrable_const (1:ℝ)).mono'
    (((char_cont l).measurable.comp (measurable_const.mul measurable_id)).norm.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp only [norm_norm]; exact char_norm m _)

include l in
theorem modes_int (S : Finset ℤ) (d : ℤ → ℂ) (a b : ℝ) :
    Integrable (modes m S d a b) m := by
  unfold modes
  exact integrable_finsetSum _ fun z _ => (char_int l (freq a b z)).const_mul _

theorem modes_estimate (S : Finset ℤ) {d : ℤ → ℂ} {D U a b : ℝ}
    (hD : ∀ i ∈ S, ‖d i‖ ≤ D) (hu : 0 < U)
    (he : ∀ z ∈ S ×ˢ S, U^2 ≤ |freq a b z|) :
    (∫ x, modes m S d a b x ∂m) ≤
      (S.card:ℝ)^2*(D*D*(√(charCost l)/U)) := by
  unfold modes
  rw [integral_finsetSum _ (fun z _ => (char_int l (freq a b z)).const_mul ‖d z.1*d z.2‖)]
  calc
    _ ≤ ∑ _z ∈ S ×ˢ S, D*D*(√(charCost l)/U) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp hz
      have hp := (norm_nonneg _).trans (hD _ h₁)
      rw [integral_const_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hD _ h₁) (hD _ h₂) (norm_nonneg _) hp)
        (char_first l hu (he z hz)) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem wave_nonzero {f : ℝ → ℂ} (hz : unitCoeff f 0 = 0) (T : ℕ) :
    partialWave f T = wave (activeModes (T^4)) (unitCoeff f) := by
  funext x
  unfold partialWave wave activeModes band
  simp [hz]

theorem active_card (n : ℕ) : (activeModes n).card = 2*n := by
  rw [activeModes,card_erase_of_mem (by simp),Int.card_Icc]
  omega

theorem active_coeff {f : ℝ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i : ℤ, i ≠ 0 → ‖unitCoeff f i‖ ≤ C/|(i:ℝ)|) (n : ℕ) :
    ∀ i ∈ activeModes n, ‖unitCoeff f i‖ ≤ C := by
  intro i hi
  have hn := active_ne n i hi
  have ha : 1 ≤ |(i:ℝ)| := by
    have : (1:ℤ) ≤ |i| := by have h₀ := abs_pos.mpr hn; omega
    exact_mod_cast this
  exact (h i hn).trans (div_le_self hc ha)

theorem active_small (n : ℕ) (i : ℤ) (hi : i ∈ activeModes n) : i.natAbs ≤ n := by
  have := mem_Icc.mp (mem_erase.mp hi).2
  omega

theorem pair_gap {a b : ℝ} {T : ℕ}
    (he : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ T^4 → q.natAbs ≤ T^4 →
      (T:ℝ)^20 < |(p:ℝ)*a+(q:ℝ)*b|) :
    ∀ z ∈ activeModes (T^4) ×ˢ activeModes (T^4), ((T:ℝ)^10)^2 ≤ |freq a b z| := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  rw [← pow_mul]
  exact (he _ _ (Or.inl (active_ne _ _ h₁)) (active_small _ _ h₁) (active_small _ _ h₂)).le

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} (l : BandLaw m)

def major (l : BandLaw m) (f : ℝ → ℂ) (C a b : ℝ) (T : ℕ) (u : ℝ) :=
  modes m (activeModes (T^4)) (unitCoeff f) a b u + pairCost l f C/(T:ℝ)^2

def rate (l : BandLaw m) (f : ℝ → ℂ) (C : ℝ) :=
  4*C^2*√(charCost l)+pairCost l f C

structure centered (f : ℝ → ℂ) (C : ℝ) : Prop where
  sq : MemLp f 2 (volume.restrict (Set.Ioc 0 1))
  meas : Measurable f
  period : Function.Periodic f 1
  mean : unitCoeff f 0 = 0
  nn : 0 ≤ C
  decay : ∀ i : ℤ, i ≠ 0 → ‖unitCoeff f i‖ ≤ C/|(i:ℝ)|

variable [IsProbabilityMeasure m] {f : ℝ → ℂ} {C a b : ℝ} {T : ℕ}

theorem major_bound (hf : centered f C) (hT : 0 < T)
    {u : ℝ} (ha : 1 ≤ a*u) (hb : 1 ≤ b*u) :
    ‖pairAvg m f (a*u) (b*u)‖ ≤ major l f C a b T u := by
  have he := truncate_pair l hf.sq hf.meas hf.period hf.decay ha hb hT
  rw [wave_nonzero hf.mean] at he
  exact (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add (modes_bound _ _ _ _ _) he)

theorem major_int (l : BandLaw m) (f : ℝ → ℂ) (C a b : ℝ) (T : ℕ) :
    Integrable (major l f C a b T) m :=
  (modes_int l _ _ _ _).add (integrable_const _)

theorem major_cost (hf : centered f C) (hT : 0 < T)
    (he : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ T^4 → q.natAbs ≤ T^4 →
      (T:ℝ)^20 < |(p:ℝ)*a+(q:ℝ)*b|) :
    (∫ u, major l f C a b T u ∂m) ≤ rate l f C/(T:ℝ)^2 := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have h := modes_estimate l _ (active_coeff hf.nn hf.decay _) (by positivity) (pair_gap he)
  unfold major
  rw [integral_add (modes_int l _ _ _ _) (integrable_const _),integral_const,
    probReal_univ,one_smul]
  refine (add_le_add h (le_refl _)).trans ?_
  rw [active_card,rate]
  push_cast
  exact le_of_eq (by field_simp;ring)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)

def centeredRow (y : A) (x : ℝ) : ℂ := ((b.ratio x y-1:ℝ):ℂ)

def rowCost (y : A) := ∑ i : I, ‖channelCenter (fun j => (b.W j).real {y}) (b.ref.real {y}) i‖ / π

def cross (x z : ℝ) := ∫ y, b.ratio z y ∂b.row x

variable [MeasurableSingletonClass A] [Fintype A]

theorem cross_bounds (x z : ℝ) : 0 ≤ cross b x z ∧ cross b x z ≤ b.peak := by
  refine ⟨integral_nonneg (b.nonneg z),?_⟩
  have h (y : A) : b.ratio z y ≤ b.peak := by
    simpa only [Rows.step,Set.mem_univ,ite_true] using b.step_peak Set.univ 1 z y
  exact (integral_mono (Integrable.of_finite) (integrable_const _)
    (show b.ratio z ≤ fun _ => b.peak from h)).trans (by simp)

theorem cross_eq (x z : ℝ) :
    ((cross b x z - 1:ℝ):ℂ) =
      ∑ y : A, (b.ref.real {y}:ℂ)*(centeredRow b y x*centeredRow b y z) := by
  have h (ν : Measure A) [IsProbabilityMeasure ν] : ∑ y : A, ν.real {y} = 1 := by
    rw [sum_measureReal_singleton,coe_univ,probReal_univ]
  have he : cross b x z-1 = ∑ y : A, b.ref.real {y}*((b.ratio x y-1)*(b.ratio z y-1)) := by
    unfold cross
    rw [integral_fintype (Integrable.of_finite)]
    simp only [smul_eq_mul]
    have ha (y : A) : b.ref.real {y}*((b.ratio x y-1)*(b.ratio z y-1)) =
        (b.row x).real {y}*b.ratio z y-(b.row x).real {y}-(b.row z).real {y}+b.ref.real {y} := by
      have hh := b.positive_real y
      unfold ratio
      field_simp
      ring
    simp only [ha,sum_add_distrib,sum_sub_distrib,h]
    ring
  rw [he,Complex.ofReal_sum]
  simp only [centeredRow,Complex.ofReal_mul]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)

theorem row_center (y : A) : centered (centeredRow b y) (rowCost b y) := by
  let W := fun j => (b.W j).real {y}
  let p := b.ref.real {y}
  let c := channelCenter W p
  have hw : intervalWave univ b.left b.right c = centeredRow b y :=
    intervalWave_label b.partition c
  have he := intervalWave_eq univ b.left b.right c
  rw [hw] at he
  have hz := centered_mean univ b.left b.right b.cuts (partition_length b.partition b.cuts)
    W (b.positive_real y) (b.mixture y).symm
  rw [show intervalWave univ b.left b.right (channelCenter W (b.ref.real {y})) =
    centeredRow b y from hw] at hz
  refine ⟨step_memLp _ _ _ _ he,?_,?_,step_fourier_zero hz,
    sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) pi_pos.le,
    step_fourier_estimate _ _ _ _ b.cuts he⟩
  · rw [← hw]
    exact intervalWave_measurable _ _ _ _
  rw [← hw]
  exact intervalWave_periodic _ _ _ _

variable [MeasurableSingletonClass A] [Fintype A]

theorem cross_meas : Measurable (fun z : ℝ × ℝ => cross b z.1 z.2) := by
  have he (z : ℝ × ℝ) : cross b z.1 z.2 =
      ∑ y : A, (b.row z.1).real {y} * b.ratio z.2 y := by
    rw [cross,integral_fintype (Integrable.of_finite)]
    simp only [smul_eq_mul]
  simp_rw [he]
  apply Finset.measurable_sum
  intro y _
  have hm := b.ratio_measurable.comp
    (measurable_snd.prodMk (measurable_const (a:=y)) :
      Measurable fun z : ℝ × ℝ => (z.2,y))
  have ht := b.ratio_measurable.comp
    (measurable_fst.prodMk (measurable_const (a:=y)) :
      Measurable fun z : ℝ × ℝ => (z.1,y))
  have h (x : ℝ) : (b.row x).real {y} = b.ratio x y*b.ref.real {y} :=
    (div_mul_cancel₀ _ (b.positive_real y).ne').symm
  simp_rw [h]
  exact (ht.mul_const _).mul hm

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]

def crossAvg (m : Measure ℝ) (a d : ℝ) := ∫ x, cross b (a*x) (d*x) ∂m

theorem cross_int (m : Measure ℝ) [IsProbabilityMeasure m] (a d : ℝ) :
    Integrable (fun x => cross b (a*x) (d*x)) m := by
  have hm : Measurable (fun x => cross b (a*x) (d*x)) :=
    (cross_meas b).comp ((measurable_const.mul measurable_id).prodMk
      (measurable_const.mul measurable_id))
  apply (integrable_const b.peak).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (cross_bounds b _ _).1]
  exact (cross_bounds b _ _).2

theorem avg_eq (l : BandLaw m) {a d : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ((crossAvg b m a d - 1:ℝ):ℂ) =
      ∑ y : A, (b.ref.real {y}:ℂ)*pairAvg m (centeredRow b y) a d := by
  have hi (y : A) : Integrable (fun x =>
      (b.ref.real {y}:ℂ)*(centeredRow b y (a*x)*centeredRow b y (d*x))) m := by
    have h := row_center b y
    have hh : Integrable (fun x => centeredRow b y (a*x)*centeredRow b y (d*x)) m :=
      (dilation_bound l h.sq h.meas h.period ha).1.integrable_mul
        (dilation_bound l h.sq h.meas h.period hd).1
    exact hh.const_mul _
  have he : crossAvg b m a d-1 = ∫ x, (cross b (a*x) (d*x)-1) ∂m := by
    rw [integral_sub (cross_int b m a d) (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  rw [he,← integral_complex_ofReal]
  simp_rw [cross_eq]
  rw [integral_finsetSum _ (fun y _ => hi y)]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]


def channelRate (l : BandLaw m) :=
  ∑ y : A, b.ref.real {y} * rate l (centeredRow b y) (rowCost b y)

def majorCross (l : BandLaw m) (a d : ℝ) (T : ℕ) (u : ℝ) :=
  ∑ y : A, b.ref.real {y} * major l (centeredRow b y) (rowCost b y) a d T u

theorem cross_major (l : BandLaw m) {a d u : ℝ} {T : ℕ}
    (ha : 1 ≤ a*u) (hd : 1 ≤ d*u) (hT : 0 < T) :
    |crossAvg b m (a*u) (d*u) - 1| ≤ majorCross b l a d T u := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,avg_eq b l ha hd]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro y _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (major_bound l (row_center b y) hT ha hd) measureReal_nonneg

omit [MeasurableSingletonClass A] in
theorem major_cross_int (l : BandLaw m) (a d : ℝ) (T : ℕ) :
    Integrable (majorCross b l a d T) m := by
  unfold majorCross
  exact integrable_finsetSum _ fun y _ => (major_int l _ _ _ _ _).const_mul _

omit [MeasurableSingletonClass A] in
theorem major_cross_cost (l : BandLaw m) {a d : ℝ} {T : ℕ} (hT : 0 < T)
    (he : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ T^4 → q.natAbs ≤ T^4 →
      (T:ℝ)^20 < |(p:ℝ)*a+(q:ℝ)*d|) :
    (∫ u, majorCross b l a d T u ∂m) ≤ |channelRate b l|/(T:ℝ)^2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  unfold majorCross channelRate
  rw [integral_finsetSum _ (fun y _ =>
    (major_int l (centeredRow b y) (rowCost b y) a d T).const_mul (b.ref.real {y})),sum_div]
  apply sum_le_sum
  intro y _
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (major_cost l (row_center b y) hT he) measureReal_nonneg

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def clear (T : ℕ) (a d : ℝ) :=
  (T:ℝ)^20 ≤ a ∧ (T:ℝ)^20 ≤ d ∧
  ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → p.natAbs ≤ T^4 → q.natAbs ≤ T^4 →
    (T:ℝ)^20 < |(p:ℝ)*a+(q:ℝ)*d|

theorem clear_meas {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (T : ℕ)
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | clear T (f x) (g x)} := by
  unfold clear
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (measurableSet_le measurable_const hf).inter
    ((measurableSet_le measurable_const hg).inter ?_)
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_const.mul hf).add (measurable_const.mul hg)))

theorem clear_high {x : Scales} {H w v : ℝ} {i n : ℕ}
    (hg : goodPath H x) (he : high (total x) (exp w) (exp v) i n 4 20) :
    clear (2^n) (productPhase x w (i-2)) (productPhase x v (i-2)) := by
  have h (p q : ℤ) (hn : p ≠ 0 ∨ q ≠ 0) (hp : p.natAbs ≤ ((2:ℕ)^n)^4)
      (hq : q.natAbs ≤ ((2:ℕ)^n)^4) :
      (↑((2:ℕ)^n):ℝ)^20 < |(p:ℝ)*productPhase x w (i-2)+(q:ℝ)*productPhase x v (i-2)| := by
    rw [prod_phase_exp hg,prod_phase_exp hg,exp_add,exp_add,← mul_assoc,← mul_assoc,
      ← add_mul,abs_mul,abs_of_pos (exp_pos _),mul_comm]
    push_cast
    exact he p q hn hp hq
  refine ⟨?_,?_,h⟩
  · have ha := h 1 0 (by simp) (by simp [Nat.one_le_iff_ne_zero]) (by simp)
    simpa only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,prod_phase_exp hg,
      abs_of_pos (exp_pos _)] using ha.le
  have hd := h 0 1 (by simp) (by simp) (by simp [Nat.one_le_iff_ne_zero])
  simpa only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,prod_phase_exp hg,
    abs_of_pos (exp_pos _)] using hd.le

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]



theorem cross_excess (l : BandLaw m) {T : ℕ} (hT : 0 < T) (hL : 1 ≤ (T:ℝ)^20*l.a)
    {a d : ℝ} (he : clear T a d) :
    (∫ u, max 0 (crossAvg b m (a*u) (d*u)-1) ∂m) ≤ |channelRate b l|/(T:ℝ)^2 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => le_max_left _ _)
    (major_cross_int b l a d T) ?_).trans (major_cross_cost b l hT he.2.2)
  filter_upwards [l.support] with u hu
  have h₁ := hL.trans (mul_le_mul he.1 hu.1 l.ha.le ((by positivity : 0 ≤ (T:ℝ)^20).trans he.1))
  have h₂ := hL.trans (mul_le_mul he.2.1 hu.1 l.ha.le
    ((by positivity : 0 ≤ (T:ℝ)^20).trans he.2.1))
  exact (max_le (abs_nonneg _) (le_abs_self _)).trans (cross_major b l h₁ h₂ hT)

def jointFactor (w : ℝ) (v : ℕ → ℝ) (T i : ℕ) (x : Scales) :=
  if clear T (productPhase x w (i-2)) (productPhase x (v i) (i-2))
  then cross b (productPhase x w i) (productPhase x (v i) i) else 0

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem phase_past {j k : ℕ} (h : j < k) (x : Scales) (w u : ℝ) :
    productPhase (Function.update x k u) w j = productPhase x w j := by
  unfold productPhase
  congr 1
  exact prod_congr rfl fun i hi => Function.update_of_ne
    (show i ≠ k by have := (mem_Icc.mp hi).2; omega) _ _

theorem phase_today {j : ℕ} (hj : 1 ≤ j) (x : Scales) (w u : ℝ) :
    productPhase (Function.update x j u) w j = productPhase x w (j-1)*u := by
  rw [← phase_past (show j-1 < j by omega) x w u]
  unfold productPhase
  have hh := prod_Icc_succ_top (f:=Function.update x j u) (show 1 ≤ j-1+1 by omega)
  rw [Nat.sub_add_cancel hj] at hh
  rw [hh,Function.update_self,mul_assoc]

def twoFresh (x : Scales) (j : ℕ) (u t : ℝ) :=
  Function.update (Function.update x (j-1) u) j t

theorem phase_two {j : ℕ} (hj : 2 ≤ j) (x : Scales) (w u t : ℝ) :
    productPhase (twoFresh x j u t) w j = productPhase x w (j-2)*u*t := by
  rw [twoFresh,phase_today (by omega),phase_today (by omega),Nat.sub_sub]

theorem phase_before {j : ℕ} (hj : 2 ≤ j) (x : Scales) (w u t : ℝ) :
    productPhase (twoFresh x j u t) w (j-2) = productPhase x w (j-2) := by
  rw [twoFresh,phase_past (by omega),phase_past (by omega)]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]




omit [IsProbabilityMeasure m] in
theorem joint_adapted (w : ℝ) (v : ℕ → ℝ) (T : ℕ) (s : Finset ℕ) :
    adapted (jointFactor b w v T) b.peak s := by
  intro i _
  refine ⟨?_,?_,?_⟩
  · have ha := clear_meas T (phase_m w (i-2)) (phase_m (v i) (i-2))
    exact Measurable.ite ha ((cross_meas b).comp
      ((phase_m w i).prodMk (phase_m (v i) i))) measurable_const
  · intro x
    unfold jointFactor
    split
    · exact cross_bounds b _ _
    exact ⟨le_rfl,zero_le_one.trans b.peak_one⟩
  intro k hk x u
  unfold jointFactor
  rw [phase_past (show i-2 < k by omega),phase_past (show i-2 < k by omega),
      phase_past hk,phase_past hk]

theorem fresh_excess (l : BandLaw m) (w : ℝ) (v : ℕ → ℝ) {T i : ℕ}
    (hT : 0 < T) (hL : 1 ≤ (T:ℝ)^20*l.a) (hi : 2 ≤ i) (x : Scales) :
    average m (i-1) (excess m i (jointFactor b w v T i)) x ≤ |channelRate b l|/(T:ℝ)^2 := by
  change (∫ u, max 0 ((∫ t, jointFactor b w v T i (twoFresh x i u t) ∂m)-1) ∂m) ≤ _
  simp only [jointFactor,phase_before hi,phase_two hi]
  by_cases he : clear T (productPhase x w (i-2)) (productPhase x (v i) (i-2))
  · simp only [ite_eq_left he]
    exact cross_excess b l hT hL he
  simp only [ite_eq_right he,integral_zero,zero_sub,max_eq_left (by norm_num : -(1:ℝ) ≤ 0)]
  positivity

theorem joint_moment (l : BandLaw m) (w : ℝ) (v : ℕ → ℝ) {T : ℕ}
    (hT : 0 < T) (hL : 1 ≤ (T:ℝ)^20*l.a)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) :
    (∫ x, many (jointFactor b w v T) s x ∂Measure.infinitePi (fun _ => m)) ≤
      (1+|channelRate b l|/(T:ℝ)^2*b.peak)^s.card := by
  refine two_date_product (joint_adapted b w v T s) b.peak_one (by positivity)
    (fun i hi => by have := hs i hi;omega) ?_
  exact fun i hi => fresh_excess b l w v hT hL (hs i hi)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]


theorem letter_moment (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (S : Finset ℕ) (ℓ : ℕ → A → ℝ) :
    Integrable (testLikelihood S ℓ) (Measure.infinitePi p) ∧
      (∫ x, testLikelihood S ℓ x ∂Measure.infinitePi p) = ∏ j ∈ S, ∫ a, ℓ j a ∂p j := by
  have hi : ∀ j ∈ S, Integrable (ℓ j) (p j) := fun _ _ => Integrable.of_finite
  let X (j : ℕ) (x : ℕ → A) := ℓ j (x j)
  have hX : ∀ j, Measurable (X j) :=
    fun j => (measurable_of_countable (ℓ j)).comp (measurable_pi_apply j)
  have hind : iIndepFun X (Measure.infinitePi p) :=
    iIndepFun_infinitePi (P := p) (X := ℓ) fun j => measurable_of_countable (ℓ j)
  have hl (j : ℕ) : HasLaw (fun x : ℕ → A => x j) (p j) (Measure.infinitePi p) :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval p j⟩
  have hprod : Integrable (∏ j ∈ S, X j) (Measure.infinitePi p) ∧
      (∫ x, (∏ j ∈ S, X j) x ∂Measure.infinitePi p) = ∏ j ∈ S, ∫ a, ℓ j a ∂p j := by
    induction S using Finset.cons_induction with
    | empty =>
      simp
      exact integrable_const (1:ℝ)
    | cons j T hj ih =>
      obtain ⟨hT, he⟩ := ih (fun i h => hi i (mem_cons.mpr (.inr h)))
      have hj' := hi j (mem_cons.mpr (.inl rfl))
      have hij := (hind.indepFun_finsetProd_of_notMem hX hj).symm
      have hx : Integrable (X j) (Measure.infinitePi p) := (hl j).integrable_comp hj'
      rw [prod_cons, prod_cons]
      refine ⟨hij.integrable_mul hx hT, ?_⟩
      rw [hij.integral_mul_eq_mul_integral hx.1 hT.1, he]
      exact congrArg (fun r => r * _) ((hl j).integral_comp hj'.1)
  have eq : testLikelihood S ℓ = ∏ j ∈ S, X j := by
    ext x
    rw [Finset.prod_apply]
    rfl
  rw [eq]
  exact hprod

theorem letter_tail (s : Finset ℕ) (X Z : ℕ → ℝ) (p : ℕ → Measure A)
    [∀ j, IsProbabilityMeasure (p j)] (hs : ∀ j ∈ s, p j = b.row (X j)) (u : ℝ) :
    (Measure.infinitePi p).real {y : Letters A | (∀ j ∈ s, 0 < b.ratio (Z j) (y j)) ∧
      u ≤ ∑ j ∈ s, log (b.ratio (Z j) (y j))} ≤
      exp (-u) * ∏ j ∈ s, cross b (X j) (Z j) := by
  let g := fun j => b.ratio (Z j)
  obtain ⟨hi,he⟩ := letter_moment p s g
  have hn (y : Letters A) : 0 ≤ testLikelihood s g y := prod_nonneg fun _ _ => b.nonneg _ _
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (exp u)
  rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le).trans
    (hm.trans (le_of_eq (he.trans (prod_congr rfl fun j hj => by rw [hs j hj];rfl))))
  rintro y ⟨hp,hu⟩
  exact log_test s g y hp hu

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]


def trial (s : Finset ℕ) (v : ℕ → ℝ) (T : ℕ) (u : ℝ) : Set (Physical A) :=
  {z | (∀ i ∈ s, clear T (productPhase z.1.1 z.1.2 (i-2))
      (productPhase z.1.1 (v i) (i-2))) ∧
    (∀ i ∈ s, 0 < b.ratio (productPhase z.1.1 (v i) i) (z.2 i)) ∧
    u ≤ ∑ i ∈ s, log (b.ratio (productPhase z.1.1 (v i) i) (z.2 i))}

set_option maxHeartbeats 1200000 in
theorem trial_meas (s : Finset ℕ) (v : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    MeasurableSet (trial b s v T u) := by
  have hm (i : ℕ) :
      Measurable fun z : Physical A => b.ratio (productPhase z.1.1 (v i) i) (z.2 i) := by
    have hh : Measurable fun z : Physical A => (productPhase z.1.1 (v i) i,z.2 i) :=
      ((phase_m (v i) i).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hh' := b.ratio_measurable.comp hh
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hh'
    exact hh'
  unfold trial
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_) ?_
  · apply clear_meas <;> unfold productPhase <;> fun_prop
  exact MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (hm i))
    (measurableSet_le measurable_const (measurable_fun_sum _ fun i _ => (hm i).log))

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]


variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]

set_option maxHeartbeats 1250000 in
theorem trial_bound (hq : ∀ j ∈ O, q j = b.ref) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 2 ≤ i ∧ i ∈ O) (v : ℕ → ℝ) {T : ℕ}
    (hT : 0 < T) (hL : 1 ≤ (T:ℝ)^20*l.a) (u : ℝ) :
    (b.experiment O q (fun _ => m) μ₀ hq).real (trial b s v T u) ≤
      exp (-u) * (1+|channelRate b l|/(T:ℝ)^2*b.peak)^s.card := by
  refine mix m μ₀ (b.law O q) (b.law_measurable O q hq) _ (trial_meas b s v T u) ?_
  intro w
  let G := jointFactor b w v T
  have hg := joint_adapted b w v T s
  have hi := many_int m hg
  let E := {z : Scales × Letters A | ((z.1,w),z.2) ∈ trial b s v T u}
  have hm : MeasurableSet E := (trial_meas b s v T u).preimage
    (show Measurable (fun z : Scales × Letters A => ((z.1,w),z.2)) by fun_prop)
  rw [channel_event _ _ _ _ hm]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (hi.const_mul (exp (-u))) (ae_of_all _ ?_)).trans ?_
  · intro x
    change (Measure.infinitePi (b.law O q (x,w))).real {y | ((x,w),y) ∈ trial b s v T u} ≤
      exp (-u)*many G s x
    by_cases ha : ∀ i ∈ s, clear T (productPhase x w (i-2)) (productPhase x (v i) (i-2))
    · have hh : many G s x = ∏ i ∈ s, cross b (productPhase x w i) (productPhase x (v i) i) :=
        prod_congr rfl fun i hi' => ite_eq_left (ha i hi')
      rw [hh]
      exact (measureReal_mono (fun _ h' => h'.2)).trans
        (letter_tail b s (productPhase x w) (fun i => productPhase x (v i) i)
          (b.law O q (x,w)) (fun i hi' => ite_eq_left (hs i hi').2) u)
    have hn : {y | ((x,w),y) ∈ trial b s v T u} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h' => ha h'.1)
    rw [hn,measureReal_empty]
    exact mul_nonneg (exp_pos _).le (many_nn hg x)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (joint_moment b l w v hT hL s (fun i hi' => (hs i hi').1))
    (exp_pos _).le

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem absorb_square {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C * ((l:ℝ)+1)^2 ≤ ((2:ℝ)^l)^a := by
  have hr : (1:ℝ) < 2^a := Real.one_lt_rpow (by norm_num) ha
  have ht := fun k : ℕ => tendsto_pow_const_div_const_pow_of_one_lt k hr
  have hlim : Tendsto (fun l : ℕ => C*((l:ℝ)+1)^2 / ((2:ℝ)^a)^l) atTop (nhds 0) := by
    have he := (((ht 2).add ((ht 1).const_mul 2)).add (ht 0)).const_mul C
    simp only [mul_zero, zero_add] at he
    refine he.congr' (Eventually.of_forall fun l => ?_)
    simp only [pow_zero, pow_one]
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with l hl
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (l:ℝ),
    Real.rpow_mul_natCast (by norm_num)]
  change C*((l:ℝ)+1)^2 / ((2:ℝ)^a)^l < 1 at hl
  simpa only [one_mul] using ((div_lt_iff₀ (by positivity)).mp hl).le

theorem quarter_summable (c : ℝ) :
    Summable (fun l : ℕ => exp (c*((l:ℝ)+1)^2 - ((2:ℝ)^l)^(9/20:ℝ)/4)) := by
  apply summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [absorb_square (by norm_num : (0:ℝ) < 9/20) (4*(|c|+1))] with l hl
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ((l:ℝ)+1)),
    sq_nonneg (l:ℝ), Nat.cast_nonneg (α := ℝ) l]

variable {κ : Type*} (G : EpochGrid κ)

def price (n : ℕ) (c : Candidate κ) :=
  meshTax (G.steps n c.1)+((2:ℝ)^n)^(9/20:ℝ)/4

theorem price_sum :
    Summable fun n => ∑ j ∈ candidates G n, exp (-(price G n j)) := by
  obtain ⟨B,hb,h⟩ := mesh_paths_epoch G.hp G.hc G.A
  let a := fun n : ℕ => max G.A B*((n:ℝ)+1)^2
  refine likelihood_budget_of_counts G.choices (fun n j => meshPaths (G.steps n j))
    (fun n j => meshTax (G.steps n j)) a (fun n => ((2:ℝ)^n)^(9/20:ℝ)/4) ?_ ?_ ?_
  · exact fun n => (G.count n).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · intro n j hj
    exact (h n _ (G.valid n j hj) (G.length n j hj)).trans (Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) _))
  simpa only [a,mul_assoc] using quarter_summable (2*max G.A B)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem buffer_le (n : ℕ) : (buffer n:ℝ) ≤ 2*((2:ℝ)^n)^(1/8:ℝ) := by
  have he : 1 ≤ ((2:ℝ)^n)^(1/8:ℝ) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  unfold buffer
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ((2:ℝ)^n)^(1/8:ℝ))]

theorem lost_budget (J : ℕ) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ((↑(1+(2*(J*(n+1)+1)+1)*(2*buffer n)):ℝ))*D ≤ ((2:ℝ)^n)^(9/20:ℝ)/4 := by
  filter_upwards [absorb_square (by norm_num : (0:ℝ) < 13/40)
    (4*D*(8*(J:ℝ)+13))] with n hn
  let X := ((2:ℝ)^n)^(1/8:ℝ)
  have hx : 1 ≤ X := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  have hp := zero_le_one.trans hx
  have h₁ : (2*((J:ℝ)*(n+1)+1)+1)*2 ≤ (4*(J:ℝ)+6)*((n:ℝ)+1)^2 := by
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (show 0 ≤ (n:ℝ)^2+n by positivity)]
  have h₂ := mul_le_mul h₁ (buffer_le n) (Nat.cast_nonneg _) (by positivity)
  have h₃ : 1 ≤ ((n:ℝ)+1)^2 * X := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by simp)) hx
  have h₄ := mul_le_mul_of_nonneg_right hn hp
  unfold X at h₄
  rw [← Real.rpow_add (by positivity),show (13/40:ℝ)+1/8 = 9/20 by norm_num] at h₄
  push_cast
  unfold X at h₃
  linarith only [h₄,mul_le_mul_of_nonneg_right h₂ hd,mul_le_mul_of_nonneg_right h₃ hd]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem product_constant {T H n : ℕ} {C M : ℝ} (ht : 0 < T) (hn : n ≤ (H+1)*T)
    (hc : 0 ≤ C) (hm : 0 ≤ M) :
    (1+C/(T:ℝ)^2*M)^n ≤ exp (((H:ℝ)+1)*C*M) := by
  have ht₁ : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have ht' := zero_lt_one.trans_le ht₁
  have hs : (n:ℝ) ≤ ((H:ℝ)+1)*T := by exact_mod_cast hn
  refine (pow_le_pow_left₀ (by positivity)
    (show 1+C/(T:ℝ)^2*M ≤ exp (C/(T:ℝ)^2*M) by linarith [add_one_le_exp (C/(T:ℝ)^2*M)]) n).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [show ((H:ℝ)+1)*T*(C/(T:ℝ)^2*M) = ((H:ℝ)+1)*C*M/T by field_simp]
  exact div_le_self (by positivity) ht₁

theorem kept_spec {r : Resets} {B : Budget} {O : Set ℕ} {m n h : ℕ} {c : Candidate Code}
    (hc : c ∈ candidates (grid r B) n) (hm : 2 ≤ m) :
    (kept r O m n h c).card ≤ (B.H+1)*2^n ∧
    ∀ i ∈ kept r O m n h c, 2 ≤ i ∧ i ∈ O := by
  have hs : kept r O m n h c ⊆ selected r O m n c := filter_subset _ _
  constructor
  · rw [← card_range ((B.H+1)*2^n)]
    exact card_le_card fun i hi => mem_range.mpr ((code_bounds hc).2 i (hs hi))
  intro i hi
  obtain ⟨hj,ho⟩ := used_valid (hs hi)
  exact ⟨hm.trans hj,ho⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]


variable (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (l : BandLaw m)
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]


def gridTrial (r : Resets) (B : Budget) (O : Set ℕ) (M n : ℕ) (c : Candidate Code) :=
  trial b (kept r O M n (buffer n) c) (decode B n r O M c) (2^n) (price (grid r B) n c)

include l in
theorem no_trials (hq : ∀ j ∈ O, q j = b.ref) (r : Resets) (B : Budget) :
    ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq, ∀ M : ℕ, 2 ≤ M →
      ∀ᶠ n : ℕ in atTop, ∀ c ∈ candidates (grid r B) n, z ∉ gridTrial b r B O M n c := by
  let P := b.experiment O q (fun _ => m) μ₀ hq
  let G := grid r B
  let K := exp (((B.H:ℝ)+1)*|channelRate b l| *b.peak)
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ (↑((2:ℕ)^n):ℝ)^20*l.a := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (1/l.a))] with n hn
    rw [Nat.cast_pow,Nat.cast_ofNat]
    have ht := (div_le_iff₀ l.ha).mp hn
    exact ht.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) l.ha.le)
  apply ae_all_iff.mpr
  intro M
  by_cases hm : 2 ≤ M
  · let E := fun n => ⋃ c ∈ candidates G n, gridTrial b r B O M n c
    have hs : Summable fun n => P.real (E n) := by
      apply ((price_sum G).mul_right K).of_norm_bounded_eventually_nat
      filter_upwards [hL] with n hn
      rw [Real.norm_of_nonneg measureReal_nonneg,sum_mul]
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum ?_)
      intro c hc
      obtain ⟨h₁,h₂⟩ := kept_spec (O:=O) (h:=buffer n) (r:=r) (B:=B) hc hm
      exact (trial_bound b O μ₀ l hq _ h₂ (decode B n r O M c) (by positivity) hn
        (price G n c)).trans (mul_le_mul_of_nonneg_left
          (product_constant (by positivity) h₁ (abs_nonneg _) (zero_le_one.trans b.peak_one))
          (exp_pos _).le)
    have ht := hs.tsum_ofReal_ne_top
    simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
    filter_upwards [ae_eventually_notMem ht] with z hz _
    filter_upwards [hz] with n hn c hc he
    exact hn (Set.mem_iUnion₂.mpr ⟨c,hc,he⟩)
  exact ae_of_all _ fun _ h' => (hm h').elim

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]


omit [MeasurableSingletonClass A] in
theorem price_remains (r : Resets) (B : Budget) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ candidates (grid r B) n, ∀ (O : Set ℕ) (m : ℕ),
    let s := selected r O m n c
    ∀ (Z : ℕ → ℝ) (z : Physical A), (∀ i ∈ s, 0 < b.ratio (Z i) (z.2 i)) →
    testPenalty (grid r B) n c ≤ ∑ i ∈ s, scores b z s Z i →
    price (grid r B) n c ≤ ∑ i ∈ kept r O m n (buffer n) c, log (b.ratio (Z i) (z.2 i)) := by
  have hp := zero_le_one.trans b.peak_one
  filter_upwards [lost_budget B.J hp] with n hn c hc O m
  intro s Z z hz ht
  let t := kept r O m n (buffer n) c
  have hs : t ⊆ s := filter_subset _ _
  have hb : (∑ i ∈ s \ t, scores b z s Z i) ≤ ((2:ℝ)^n)^(9/20:ℝ)/4 := by
    refine le_trans (sum_le_card_nsmul _ _ b.peak ?_) ?_
    · intro i hi
      have h₁ := (mem_sdiff.mp hi).1
      have h₂ : b.ratio (Z i) (z.2 i) ≤ b.peak := by
        simpa only [Rows.step,Set.mem_univ,ite_true] using b.step_peak Set.univ 1 (Z i) (z.2 i)
      rw [scores,ite_eq_left h₁]
      linarith [log_le_sub_one_of_pos (hz i h₁)]
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lost_dates hc (buffer n))) hp).trans hn
  have he : (∑ i ∈ t, scores b z s Z i) =
      ∑ i ∈ t, log (b.ratio (Z i) (z.2 i)) :=
    sum_congr rfl fun _ hi => ite_eq_left (hs hi)
  rw [← sum_sdiff hs,he] at ht
  unfold testPenalty at ht
  unfold price
  change _ ≤ ∑ i ∈ t, log (b.ratio (Z i) (z.2 i))
  linarith only [ht,hb]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem around {w d : ℝ} (hd : d ≠ w) :
    ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t-d| < ε →
      apart (margin n) (exp w) (exp t) := by
  have h : Tendsto margin atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
    exact ha.inv_tendsto_atTop.congr (fun n => (one_div _).symm)
  have h₁ := ((h.const_mul 2).mul_const (exp w)).eventually
    (gt_mem_nhds (by simpa using exp_pos d : 2*0*exp w < exp d))
  have h₂ := ((h.const_mul 2).mul_const (exp d)).eventually
    (gt_mem_nhds (by simpa using exp_pos w : 2*0*exp d < exp w))
  have hp : 0 < |exp d-exp w| := abs_pos.mpr (sub_ne_zero.mpr (exp_injective.ne hd))
  have h₃ := ((h.const_mul 3).mul_const (exp w)).eventually
    (gt_mem_nhds (by simpa using hp : 3*0*exp w < |exp d-exp w|))
  obtain ⟨n,ha,hb,hc⟩ := (h₁.and (h₂.and h₃)).exists
  have he : ∀ᶠ t in 𝓝 d, apart (margin n) (exp w) (exp t) := by
    have hu : Continuous (fun t => 2*margin n*exp t) := by fun_prop
    have hv : Continuous (fun t => |exp t-exp w|) := by fun_prop
    filter_upwards [continuous_exp.continuousAt.eventually (lt_mem_nhds ha),
      (hu.tendsto d).eventually (gt_mem_nhds hb),(hv.tendsto d).eventually (lt_mem_nhds hc)]
      with t ht ht' ht''
    exact ⟨ht.le,ht'.le,ht''.le⟩
  obtain ⟨ε,hε,h'⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨n,ε,hε,fun t ht => h' (by rwa [Real.dist_eq])⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (b : Rows I A)
    [MeasurableSingletonClass A] [Fintype A] {m : Measure ℝ} [IsProbabilityMeasure m]



omit [MeasurableSingletonClass A] in
theorem force_trial {r : Resets} {B : Budget} {O : Set ℕ} {z : Physical A}
    {I₀ D a C R K χ H d ε : ℝ} (hf : free_windows b O z I₀ D a C R (8*4))
    (hC : 0 < C) (hχ : 0 < χ) (hK : 0 < K) (hR : 0 < R)
    (hg : goodPath H z.1.1) (hr : regular (total z.1.1) χ (χ/4) K)
    (ha : ∀ t : ℝ, |t-d| < ε → apart a (exp z.1.2) (exp t)) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      hits b r B O z (credible O I₀ D) d ε M n →
      ∃ c ∈ candidates (grid r B) n, z ∈ gridTrial b r B O M n c := by
  filter_upwards [high_modes r B 4 20 hf hC hχ hK hR hr] with M hM
  filter_upwards [hM,price_remains b r B] with n hn hprice
  rintro ⟨c,hc,hd,hp,ht,hscore⟩
  have hw := hn c hc hp ht
  have hu := hprice c hc O M _ z hp hscore
  let s := kept r O M n (buffer n) c
  have hs : s ⊆ selected r O M n c := filter_subset _ _
  have he (i : ℕ) : productPhase z.1.1 (decode B n r O M c i) i =
      predict r B O M (total z.1.1) n c i := by
    rw [prod_phase_exp hg,add_comm];rfl
  refine ⟨c,hc,?_,?_,?_⟩
  · intro i hi
    exact clear_high hg (hw i hi (ha _ (hd i (hs hi))))
  · intro i hi
    rw [he]
    exact hp i (hs hi)
  simp_rw [he]
  exact hu

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer


set_option maxHeartbeats 1400000 in
include l in
theorem physical_exclusion (r : Resets) (B : Budget) (hq : ∀ j ∈ O, q j = b.ref)
    {W : ℝ} (hw : ∀ᵐ w ∂μ₀, -W ≤ w) (hpos : 0 < ∫ t, log t ∂m)
    {m₀ : ℝ} (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hn : ¬ ∃ q, ∀ x, b.row x = q) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ z ∂b.experiment O q (fun _ => m) μ₀ hq,
      passes b z (credible O m₀ D) ∧ excludes b r B O z (credible O m₀ D) := by
  obtain ⟨D,R,C,hD,hR,hC,h⟩ := short_relations b O μ₀ l hq hw hpos hinfo hn
  let χ := ∫ t, log t ∂m
  have he : 0 < χ/4 := div_pos hpos (by norm_num)
  obtain ⟨K,hK,hr⟩ := regular_ae l he (show χ = ∫ t, log t ∂m from rfl)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,no_trials b O μ₀ l hq r B,(b.scales O q hq (fun _ => m) μ₀).quasiMeasurePreserving.ae hr]
    with z hz ht hg
  refine ⟨hz.1,?_⟩
  intro d hd
  obtain ⟨n,ε,hε,hsep⟩ := around hd
  refine ⟨ε,hε,Eventually.frequently ?_⟩
  have ha := force_trial b (r:=r) (B:=B) (hz.2 (8*4) n) (hC _ _) hpos hK (hR _)
    hg.1 hg.2 hsep
  filter_upwards [ha,eventually_ge_atTop 2] with M hM hM'
  filter_upwards [hM,ht M hM'] with j hj hj' hhit
  obtain ⟨c,hc,hmem⟩ := hj hhit
  exact hj' c hc hmem

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer
set_option maxHeartbeats 2000000 in
include l in
theorem physical_recovery (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ))
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    {ν : Measure D} [IsProbabilityMeasure ν] {f : Scales → D}
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Reports r f l.a l.d Γ C)
    (hf : MeasurePreserving f (Measure.infinitePi fun _ : ℕ => m) ν)
    (hn : ¬ ∃ q, ∀ x, b.row x = q) :
    ∃ K : Kernel D (Physical A), IsMarkovKernel K ∧
      ν ⊗ₘ K = (b.experiment O q (fun _ => m) μ₀ hq).map (fun z => (f z.1.1,z)) ∧
      ∀ᵐ w ∂ν, ∀ (c : ℕ → ℝ) (Z : Physical A → ℝ), Measurable Z →
        (∀ᵐ z ∂K w, corrected z c (Z z)) →
        ∀ s : Set ℝ, MeasurableSet s →
        ∃ U : Set (Letters A), MeasurableSet U ∧ InCompletedTail ((K w).map Prod.snd) U ∧
          Z ⁻¹' s =ᵐ[K w] Prod.snd ⁻¹' U := by
  have hw' : ∀ᵐ w ∂μ₀, -B ≤ w := hw.mono fun _ h => (abs_le.mp h).1
  have hcross := b.physical_crossings O μ₀ l r hq hw' m₀ v χ hσ
    hmean hinfo hvar hdisp hγ hM hupper hd hχ hg' hdv
  have : StandardBorelSpace A := by infer_instance
  obtain ⟨K,hK,ha,hb,he⟩ := fiber_full
    (hf.comp (b.scales O q hq (fun _ => m) μ₀)) measurable_id
  let ε := min (χ-γ) (Γ-χ)/3
  have hε : 0 < ε := by unfold ε; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hg₁ : γ+3*ε ≤ χ := by unfold ε; linarith [min_le_left (χ-γ) (Γ-χ)]
  have hg₂ : χ+3*ε ≤ Γ := by unfold ε; linarith [min_le_right (χ-γ) (Γ-χ)]
  obtain ⟨J,hJ,ht⟩ := typical_ae b O μ₀ l hq hw hε hmean
  let L := C/l.a
  have hL : 0 < L := div_pos hC l.ha
  let G : Budget := {
    P := 2*J+10
    C := max 0 (max (B+4*l.H) (Observer.price Γ L))
    H := ⌈max 2 (2*l.H)⌉₊
    J := ⌈4/r.δ⌉₊
    hp := by positivity
    hc := le_max_left _ _ }
  have hH : max 2 (2*l.H) ≤ (G.H:ℝ) := Nat.le_ceil _
  have h₂ : 2 ≤ (G.H:ℝ) := (le_max_left _ _).trans hH
  have hpos : 0 < ∫ t, log t ∂m := hmean ▸ hγ.trans_lt hχ
  obtain ⟨P,_,hx⟩ := physical_exclusion b O μ₀ l r G hq hw' hpos hinfo hn
  refine ⟨K,hK,?_,?_⟩
  · rw [Kernel.map_id] at ha
    exact ha
  filter_upwards [hb,he _ ht,he _ hcross,he _ hx] with w hw₁ hw₂ hw₃ hw₄
  intro c Z hZ hz s hs'
  let S := {x : Scales | (∀ j, x j ∈ Set.Icc l.a l.d) ∧ f x = w}
  have hcl : ∀ x ∈ S, ∀ y ∈ S, Observer.close r Γ L x y := by
    intro x hx' y hy
    exact report_close l.ha hC hγ (by linarith : γ ≤ Γ) hg' hm hs hx'.1 hy.1
      (hx'.2.trans hy.2.symm)
  refine recovery_criterion (B:=G) (b:=b) (O:=O) (K w) (credible O m₀ P)
    l.H_nonneg hJ hε hγ hg₁ hg₂ hL hg' rfl ((le_max_right _ _).trans hH)
    (by exact_mod_cast h₂) (Nat.le_ceil _) (W:=B)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    S hcl c Z hZ ?_ (hw₄.mono fun _ h => h.1) (hw₄.mono fun _ h => h.2) hs'
  filter_upwards [hw₁,hw₂,hw₃,hz] with z hf' htyp hc hz'
  obtain ⟨ha',hb',hc',hd',he',hp⟩ := htyp
  exact ⟨⟨ha',hf'⟩,hb',hc',hd',he',hp,hc,hz'⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

structure Binning (m : Measure ℝ) [IsProbabilityMeasure m] (κ : Type*) where
  g : ℝ → κ
  T : Set κ
  count : T.Countable
  hg : ∀ x, g x ∈ T
  ht : ∀ i ∈ T, MeasurableSet {x | g x = i}

variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (r : Binning m κ)

def logMean (r : Binning m κ) (x : ℝ) := binConditional m r.g log (r.g x)
def noise (r : Binning m κ) (x : ℝ) := log x - logMean r x

theorem bin_m {α : Type*} [MeasurableSpace α] (f : κ → α) :
    Measurable (fun x => f (r.g x)) := by
  intro s _
  have hh : (fun x => f (r.g x)) ⁻¹' s = ⋃ i ∈ r.T ∩ f ⁻¹' s, {x | r.g x = i} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_,⟨r.hg x,h⟩,rfl⟩,by rintro ⟨_,⟨_,h⟩,rfl⟩;exact h⟩
  rw [hh]
  exact MeasurableSet.biUnion (r.count.mono (Set.inter_subset_left)) (fun i hi => r.ht i hi.1)

theorem mean_m : Measurable (logMean r) := bin_m r (binConditional m r.g log)

theorem noise_m : Measurable (noise r) := measurable_log.sub (mean_m r)

theorem mean_int (l : BandLaw m) : Integrable log m := by
  apply (integrable_const l.H).mono' measurable_log.aestronglyMeasurable
  filter_upwards [l.positive] with x hx
  rw [Real.norm_eq_abs]
  exact hx.2

theorem mean_eq (l : BandLaw m) (hi : Integrable (logMean r) m) : (∫ x, logMean r x ∂m) = ∫ x, log x ∂m := by
  let D := fun i => {x | r.g x = i}
  have h (i : κ) : m.real (D i)*binConditional m r.g log i = ∫ x in D i, log x ∂m := by
    by_cases hi : m (D i) = 0
    · rw [measureReal_def,hi,ENNReal.toReal_zero,zero_mul,Measure.restrict_eq_zero.mpr hi,
        integral_zero_measure]
    exact mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.mpr ⟨hi,measure_ne_top _ _⟩)
  let : Countable r.T := r.count.to_subtype
  let d : r.T → Set ℝ := fun i => D i.val
  have hm (i : r.T) : MeasurableSet (d i) := r.ht i.val i.property
  have hd : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj))
  have hu : ⋃ i, d i = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⟨_,r.hg x⟩,rfl⟩
  have hu' : m.restrict (⋃ i, d i) = m := by rw [hu,Measure.restrict_univ]
  refine (show ∫ x, logMean r x ∂m = ∫ x in ⋃ i, d i, logMean r x ∂m by rw [hu']).trans ?_
  rw [integral_iUnion hm hd hi.integrableOn]
  refine Eq.trans ?_ (show ∫ x in ⋃ i, d i, log x ∂m = ∫ x, log x ∂m by rw [hu'])
  rw [integral_iUnion hm hd (mean_int l).integrableOn]
  apply tsum_congr
  intro i
  refine Eq.trans (setIntegral_congr_fun (hm i) (g:=fun _ => binConditional m r.g log i.val) ?_) ?_
  · intro x hx
    unfold logMean
    rw [show r.g x = i.val from hx]
  rw [setIntegral_const,smul_eq_mul]
  exact h _

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (r : Binning m κ)

theorem noise_bound (l : BandLaw m) {δ : ℝ}
    (h : ∀ x ∈ Set.Icc l.a l.d, ∀ y ∈ Set.Icc l.a l.d, r.g x = r.g y →
      |log x-log y| ≤ δ) :
    ∀ᵐ x ∂m, |noise r x| ≤ δ := by
  let D := fun i => {x | r.g x = i}
  have hp (i : κ) : ∀ᵐ x ∂m, r.g x = i → m (D i) ≠ 0 := by
    by_cases hi : m (D i) = 0
    · filter_upwards [show ∀ᵐ x ∂m, x ∉ D i from ae_iff.mpr (by simpa using hi)] with x hx h'
      exact (hx h').elim
    exact ae_of_all _ fun _ _ => hi
  filter_upwards [l.support,(ae_ball_iff r.count).mpr (fun i _ => hp i)]
    with x hx hh
  let E := D (r.g x)
  have he : 0 < m.real E := ENNReal.toReal_pos (hh _ (r.hg x) rfl) (measure_ne_top _ _)
  have ha : ‖∫ y in E, log x-log y ∂m‖ ≤ δ*m.real E := by
    apply norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _)
    filter_upwards [l.support] with y hy hy'
    rw [Real.norm_eq_abs]
    exact h x hx y hy (Eq.symm hy')
  rw [integral_sub (integrable_const _) (mean_int l).integrableOn,setIntegral_const,
    smul_eq_mul,Real.norm_eq_abs] at ha
  apply le_of_mul_le_mul_right _ he
  rw [← abs_of_pos he,← abs_mul,abs_of_pos he] 
  change |(log x-(∫ y in E, log y ∂m)/m.real E)*m.real E| ≤ _
  rw [sub_mul,div_mul_cancel₀ _ he.ne',mul_comm (log x)]
  exact ha

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (r : Binning m κ)

theorem noise_zero (l : BandLaw m) {δ : ℝ} (hb : ∀ᵐ x ∂m, |noise r x| ≤ δ) :
    (∫ x, noise r x ∂m) = 0 := by
  have hi : Integrable (noise r) m := (integrable_const δ).mono'
    (noise_m r).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)
  have hh : log - noise r = logMean r := by
    ext x
    simp [noise]
  have hh' : Integrable (logMean r) m := hh ▸ (mean_int l).sub hi
  rw [noise_def,integral_sub (mean_int l) hh',mean_eq r l hh',sub_self]
  where noise_def : noise r = fun x => log x-logMean r x := rfl

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ}

def sums (Y : ℕ → Ω → ℝ) (n : ℕ) := ∑ i ∈ Icc 1 n, Y i

theorem sums_martingale (hm : ∀ n, StronglyMeasurable (Y n))
    (hi : iIndepFun Y μ) (ht : ∀ n, Integrable (Y n) μ)
    (hz : ∀ n, (∫ x, Y n x ∂μ) = 0) :
    Martingale (sums Y) (Filtration.natural Y hm) μ := by
  let F := Filtration.natural Y hm
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    apply Finset.stronglyMeasurable_sum
    intro i hi'
    exact (Filtration.stronglyAdapted_natural hm i).mono (F.mono (mem_Icc.mp hi').2)
  · intro n
    unfold sums
    rw [← show (fun x => ∑ i ∈ Icc 1 n, Y i x) = ∑ i ∈ Icc 1 n, Y i by
      ext;rw [Finset.sum_apply]]
    exact integrable_finsetSum _ fun i _ => ht i
  intro n
  have he : sums Y (n+1)-sums Y n = Y (n+1) := by
    rw [sums,sums,sum_Icc_succ_top (by omega),add_sub_cancel_left]
  rw [he]
  let G := fun i => MeasurableSpace.comap (Y i) inferInstance
  have hG (i : ℕ) : G i ≤ ‹MeasurableSpace Ω› := (hm i).measurable.comap_le
  have ha : Indep (F n) (G (n+1)) μ := by
    have h := indep_biSup_compl hG (show iIndep G μ from hi) (Set.Iic n)
    exact indep_of_indep_of_le_right h (le_iSup₂_of_le (n+1)
      (show n+1 ∈ (Set.Iic n)ᶜ by simp) le_rfl)
  have hf : StronglyMeasurable[G (n+1)] (Y (n+1)) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hh := condExp_indep_eq (hG (n+1)) (F.le n) hf ha.symm
  rw [hz] at hh
  exact hh

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ}

theorem sum_L1 (hi : iIndepFun Y μ) (ht : ∀ n, MemLp (Y n) 2 μ)
    (hz : ∀ n, (∫ x, Y n x ∂μ) = 0) (s : Finset ℕ) :
    eLpNorm (∑ i ∈ s, Y i) 1 μ ≤ ENNReal.ofReal (1+∑ i ∈ s, variance (Y i) μ) := by
  let X := ∑ i ∈ s, Y i
  have he (x : Ω) : X x = ∑ i ∈ s, Y i x := sum_apply _ _ _
  have hm : MemLp X 2 μ := by
    rw [show X = fun x => ∑ i ∈ s, Y i x from funext he]
    exact memLp_finsetSum s fun i _ => ht i
  have hX := hm.integrable one_le_two
  have h₁ : (∫ x, X x ∂μ) = 0 := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => (ht i).integrable one_le_two)]
    simp [hz]
  have h₂ : (∫ x, X x ^ 2 ∂μ) = ∑ i ∈ s, variance (Y i) μ := by
    have hu : variance X μ = ∑ i ∈ s, variance (Y i) μ :=
      IndepFun.variance_sum (fun i _ => ht i) (fun i _ j _ h => hi.indepFun h)
    rwa [variance_eq_sub hm,h₁,zero_pow (by decide : 2 ≠ 0),sub_zero] at hu
  have hsq := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  rw [eLpNorm_one_eq_lintegral_enorm hX.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hX]
  apply ENNReal.ofReal_le_ofReal
  have hu : (∫ x, ‖X x‖ ∂μ) ≤ ∫ x, 1+X x^2 ∂μ := by
    refine integral_mono hX.norm ((integrable_const _).add hsq) ?_
    intro x
    change ‖X x‖ ≤ 1+X x^2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (X x + 1/2)],by nlinarith [sq_nonneg (X x - 1/2)]⟩
  rw [integral_add (integrable_const _) hsq,integral_const,probReal_univ,one_smul,h₂] at hu
  exact hu

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ}

theorem series_limit (hm : ∀ n, StronglyMeasurable (Y n))
    (hi : iIndepFun Y μ) (ht : ∀ n, MemLp (Y n) 2 μ)
    (hz : ∀ n, (∫ x, Y n x ∂μ) = 0) {δ : ℕ → ℝ}
    (hb : ∀ n, ∀ᵐ x ∂μ, |Y n x| ≤ δ n)
    (hs : Summable fun n => (δ n)^2) :
    ∃ L : Ω → ℝ, Measurable L ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => ∑ i ∈ Icc 1 n, Y i x) atTop (𝓝 (L x)) := by
  have hv (i : ℕ) : variance (Y i) μ ≤ (δ i)^2 := by
    rw [variance_eq_sub (ht i),hz,zero_pow (by decide : 2 ≠ 0),sub_zero]
    have hsq : Integrable (fun x => (Y i ^ 2) x) μ :=
      (memLp_two_iff_integrable_sq (ht i).aestronglyMeasurable).mp (ht i)
    refine (integral_mono_ae hsq (integrable_const ((δ i)^2)) ?_).trans (by simp)
    filter_upwards [hb i] with x hx
    simpa only [Pi.pow_apply,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  let R : NNReal := ⟨1+∑' n, (δ n)^2,add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _)⟩
  have hB (n : ℕ) : eLpNorm (sums Y n) 1 μ ≤ (R:ENNReal) := by
    refine (sum_L1 hi ht hz (Icc 1 n)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      ((sum_le_sum fun i _ => hv i).trans (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _))))
  have ha := sums_martingale hm hi (fun i => (ht i).integrable one_le_two) hz
  have hh := ha.submartingale.ae_tendsto_limitProcess hB
  refine ⟨Filtration.limitProcess (sums Y) (Filtration.natural Y hm) μ,Filtration.stronglyMeasurable_limit_process'.measurable,?_⟩
  simpa only [sums,Finset.sum_apply] using hh

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (r : ℕ → Binning m κ)
    (l : BandLaw m)

def narrow (r : ℕ → Binning m κ) (l : BandLaw m) (δ : ℕ → ℝ) :=
  ∀ n, ∀ x ∈ Set.Icc l.a l.d, ∀ y ∈ Set.Icc l.a l.d, (r n).g x = (r n).g y →
      |log x-log y| ≤ δ n

theorem centered_series {δ : ℕ → ℝ} (hd : narrow r l δ)
    (hs : Summable fun n => (δ n)^2) :
    ∃ L : Scales → ℝ, Measurable L ∧
      ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m),
        Tendsto (fun n => ∑ i ∈ Icc 1 n, noise (r i) (x i)) atTop (𝓝 (L x)) := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  let Y := fun i (x : Scales) => noise (r i) (x i)
  have hm (i : ℕ) : MeasurePreserving (fun x : Scales => x i) P m :=
    measurePreserving_eval_infinitePi (fun _ => m) _
  have hy (i : ℕ) : StronglyMeasurable (Y i) :=
    ((noise_m _).comp (hm i).measurable).stronglyMeasurable
  have hi : iIndepFun Y P :=
    iIndepFun_infinitePi (X:=fun i => noise (r i)) (fun i => noise_m _)
  have hb (i : ℕ) : ∀ᵐ x ∂m, |noise (r i) x| ≤ δ i := noise_bound _ l (hd i)
  have ha (i : ℕ) : ∀ᵐ x ∂P, |Y i x| ≤ δ i := (hm i).quasiMeasurePreserving.ae (hb i)
  have ht (i : ℕ) : MemLp (Y i) 2 P :=
    MemLp.of_bound (hy i).aestronglyMeasurable (δ i) (by simpa only [Real.norm_eq_abs] using ha i)
  have hz (i : ℕ) : (∫ x, Y i x ∂P) = 0 := by
    have he := integral_map (hm i).measurable.aemeasurable (noise_m (r i)).aestronglyMeasurable
      (μ:=P)
    rw [(hm i).map_eq] at he
    exact he.symm.trans (noise_zero _ l (hb i))
  exact series_limit hy hi ht hz ha hs

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def envelope (r : Resets) (Γ : ℝ) (j : ℕ) :=
  if j ∈ Set.range r.s then exp (-r.g j) else exp (-Γ*j)

theorem envelope_series (r : Resets) {Γ : ℝ} (hΓ : 0 < Γ)
    (hs : Summable fun k => exp (-2*r.g (r.s k))) (C : ℝ) :
    Summable fun j => (C*envelope r Γ j)^2 := by
  let E := fun j => if j ∈ Set.range r.s then exp (-2*r.g j) else 0
  have ha : Summable E := by
    have he (j : ℕ) (hj : j ∉ Set.range r.s) : E j = 0 := ite_eq_right hj
    apply (Function.Injective.summable_iff r.mono.injective he).mp
    simpa only [E,Function.comp_def,Set.mem_range_self,ite_true] using hs
  have ht : Summable (fun j : ℕ => exp (-2*Γ*j)) := by
    refine (summable_geometric_of_lt_one (exp_pos (-2*Γ)).le
      (exp_lt_one_iff.mpr (by linarith))).congr ?_
    intro j
    rw [← Real.exp_nat_mul,mul_comm]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((ha.add ht).mul_left (C^2))
  intro j
  simp only [E,envelope,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  · rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2:ℝ)* -r.g j = -2*r.g j by ring]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [zero_add,← Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1;ring)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (r : ℕ → Binning m κ)
    (l : BandLaw m)

def packet (r : ℕ → Binning m κ) (x : Scales) := fun j => (r j).g (x j)
def cumMean (r : ℕ → Binning m κ) (d : ℕ → κ) (n : ℕ) :=
  ∑ i ∈ Icc 1 n, binConditional m (r i).g log (d i)

theorem position {δ : ℕ → ℝ} (hd : narrow r l δ)
    (hs : Summable fun n => (δ n)^2)
    {A : Type*} [MeasurableSpace A] (μ : Measure (Physical A))
    (hx : MeasurePreserving (fun z : Physical A => z.1.1) μ
      (Measure.infinitePi (fun _ : ℕ => m))) :
    ∃ Z : Physical A → ℝ, Measurable Z ∧
      ∀ᵐ z ∂μ, corrected z (cumMean r (packet r z.1.1)) (Z z) := by
  obtain ⟨L,hL,ha⟩ := centered_series r l hd hs
  refine ⟨fun z => z.1.2 + L z.1.1,(measurable_snd.comp measurable_fst).add
    (hL.comp (measurable_fst.comp measurable_fst)),?_⟩
  filter_upwards [hx.quasiMeasurePreserving.ae ha] with z hz
  apply (hz.const_add z.1.2).congr
  intro n
  simp only [noise,logMean,sum_sub_distrib,total,cumMean,packet,add_sub_assoc]

theorem packet_m [MeasurableSpace κ] : Measurable (packet r) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (r i).g := bin_m (r i) id
  exact he.comp (measurable_pi_apply _)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (p : ℕ → Binning m κ)
    (l : BandLaw m)

theorem packet_narrow {r : Resets} {Γ C : ℝ} (h : Observer.Reports r (packet p) l.a l.d Γ C) :
    narrow p l (fun i => max C l.d / l.a * envelope r Γ i) := by
  intro j x hx y hy he
  let z := fun i : ℕ => if i = j then y else x
  have hz : ∀ i, z i ∈ Set.Icc l.a l.d := by
    intro i
    unfold z
    split <;> assumption
  have hu : packet p (fun _ => x) = packet p z := by
    funext i
    by_cases hi : i = j
    · subst i
      simpa only [packet,z,ite_true] using he
    simp only [packet,z,ite_eq_right hi]
  obtain ⟨h₁,h₂⟩ := h _ _ (fun _ => hx) hz hu
  have hb : |x-y| ≤ max C l.d * envelope r Γ j := by
    unfold envelope
    split
    · rename_i hr
      obtain ⟨k,hk⟩ := hr
      have hs := h₁ k
      simp only [hk,z,ite_true] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    rename_i hr
    by_cases hj : 1 ≤ j
    · have hs := h₂ j hj hr
      simp only [z,ite_true] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    rw [show j = 0 by omega,Nat.cast_zero,mul_zero,exp_zero,mul_one]
    exact (abs_le.mpr ⟨by linarith [hx.1,hy.2,l.ha],by linarith [hy.1,hx.2,l.ha]⟩ :
      |x-y| ≤ l.d).trans (le_max_right _ _)
  unfold envelope at hb ⊢
  by_cases hj : j ∈ Set.range r.s
  · simp only [ite_eq_left hj] at hb ⊢
    exact log_diameter l.ha hx.1 hy.1 hb
  simp only [ite_eq_right hj] at hb ⊢
  exact log_diameter l.ha hx.1 hy.1 hb

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*}
    [MeasurableSpace κ] [StandardBorelSpace κ] (p : ℕ → Binning m κ)

theorem centered_fibers {A : Type*} [MeasurableSpace A] (μ : Measure (Physical A))
    (hx : MeasurePreserving (fun z : Physical A => z.1.1) μ (Measure.infinitePi (fun _ => m)))
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν] {K : Kernel (ℕ → κ) (Physical A)} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = μ.map (fun z => (packet p z.1.1,z)))
    {L : Scales → ℝ} (ha : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m),
        Tendsto (fun n => ∑ i ∈ Icc 1 n, noise (p i) (x i)) atTop (𝓝 (L x))) :
    ∀ᵐ w ∂ν, ∀ᵐ z ∂K w, corrected z (cumMean p w) (z.1.2+L z.1.1) := by
  have hm : Measurable (fun z : Physical A => (packet p z.1.1,z)) :=
    ((packet_m p).comp hx.measurable).prodMk measurable_id
  have h : ∀ᵐ z ∂μ, corrected z (cumMean p (packet p z.1.1)) (z.1.2+L z.1.1) := by
    filter_upwards [hx.quasiMeasurePreserving.ae ha] with z hz
    apply (hz.const_add z.1.2).congr
    intro n
    simp only [noise,logMean,sum_sub_distrib,total,cumMean,packet,add_sub_assoc]
  have hr : ∀ᵐ z ∂ν ⊗ₘ K, packet p z.2.1.1 = z.1 := by
    rw [hk]
    exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      (((packet_m p).comp hx.measurable).comp measurable_snd) measurable_fst)).mpr
      (ae_of_all _ fun _ => rfl)
  have hs : MeasurePreserving Prod.snd (ν ⊗ₘ K) μ := by
    refine ⟨measurable_snd,?_⟩
    rw [hk,Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have ht := hs.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_compProd hr,Measure.ae_ae_of_ae_compProd ht]
    with w hw hw'
  filter_upwards [hw,hw'] with z hz hz'
  change packet p z.1.1 = w at hz
  rw [← hz]
  exact hz'

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} (p : ℕ → Binning m κ)

def converges (p : ℕ → Binning m κ) (L : Scales → ℝ) (x : Scales) :=
  Tendsto (fun n => ∑ i ∈ Icc 1 n, noise (p i) (x i)) atTop (𝓝 (L x))

theorem packet_update (x : Scales) (u : ℝ) :
    packet p (Function.update x 1 u) =
      Function.update (packet p x) 1 ((p 1).g u) := by
  ext i
  by_cases hi : i = 1
  · subst i;simp [packet]
  simp [packet,hi]

theorem change_first {x : Scales} {u : ℝ} {L : Scales → ℝ}
    (hx : converges p L x) (hu : converges p L (Function.update x 1 u)) :
    L (Function.update x 1 u) = L x-noise (p 1) (x 1)+noise (p 1) u := by
  apply tendsto_nhds_unique hu
  refine (((hx.sub_const _).add_const _)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1:ℕ) ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,hn⟩
  have h (y : Scales) := sum_erase_add (Icc 1 n) (fun i => noise (p i) (y i)) h₁
  rw [← h x,← h (Function.update x 1 u),Function.update_self,add_sub_cancel_right]
  exact congrArg (· + noise (p 1) u) (sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (mem_erase.mp hi).1])

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


theorem position_density {D A : Type*} [MeasurableSpace D] [MeasurableSpace A]
    {μ : Measure (Physical A)} {P : Measure Scales} [IsProbabilityMeasure P]
    {p : Measure ℝ} [IsProbabilityMeasure p] 
    (hx : μ.map Prod.fst = P.prod p)
    {ν : Measure D} [IsProbabilityMeasure ν] {f : Scales → D}
    (hf : MeasurePreserving f P ν) {K : Kernel D (Physical A)} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = μ.map (fun z => (f z.1.1,z)))
    {L : Scales → ℝ} (hL : Measurable L)
    (hac : ∀ q : Measure ℝ, IsFiniteMeasure q → volume ≪ q →
      (P.prod p).map (fun z => (f z.1,z.2+L z.1)) ≪ ν.prod q) :
    ∀ᵐ w ∂ν, (K w).map (fun z => z.1.2+L z.1.1) ≪ volume := by
  obtain ⟨q,hq,ha,hb⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  let g := fun z : Physical A => z.1.2+L z.1.1
  have hg : Measurable g := (measurable_snd.comp measurable_fst).add
    (hL.comp (measurable_fst.comp measurable_fst))
  have h : ν ⊗ₘ K.map g ≪ ν ⊗ₘ Kernel.const D q := by
    have h₁ : Measurable fun z : Physical A => (f z.1.1,z) :=
      (hf.measurable.comp (measurable_fst.comp measurable_fst)).prodMk measurable_id
    have h₂ : Measurable fun z : Scales × ℝ => (f z.1,z.2+L z.1) :=
      (hf.measurable.comp measurable_fst).prodMk (measurable_snd.add (hL.comp measurable_fst))
    rw [Measure.compProd_const,Measure.compProd_map hg,hk,
      Measure.map_map (measurable_id.prodMap hg) h₁]
    have he := hac q hq ha
    rw [← hx,Measure.map_map h₂ measurable_fst] at he
    exact he
  filter_upwards [h.kernel_of_compProd] with w hw
  rw [Kernel.map_apply _ hg,Kernel.const_apply] at hw
  exact hw.trans hb

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} (l : BandLaw m)

include l in
theorem shifted_log_avoids {S : Set ℝ} (hs : MeasurableSet S) (hz : volume S = 0) (c : ℝ) :
    ∀ᵐ x ∂m, log x+c ∉ S := by
  let E := (fun x : ℝ => x+c) ⁻¹' S
  have he : MeasurableSet E := (measurable_id.add_const c) hs
  have hn : volume E = 0 :=
    ((measurePreserving_add_right volume c).measure_preimage hs.nullMeasurableSet).trans hz
  have hi : volume (exp '' E) = 0 := by
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn he
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (Real.exp_monotone.monotoneOn _),Measure.restrict_eq_zero.mpr hn,lintegral_zero_measure]
  have hμ : m ≪ volume := by rw [l.hm]; exact withDensity_absolutelyContinuous _ _
  have ho : ∀ᵐ x ∂m, x ∉ exp '' E := ae_iff.mpr (by simp only [not_not]; exact hμ hi)
  filter_upwards [l.positive,ho] with x hx ho' hm
  exact ho' ⟨log x,hm,exp_log hx.1⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} [MeasurableSpace κ]
    (p : ℕ → Binning m κ) (l : BandLaw m)

include l in
theorem avoid_slices {S : Set ((ℕ → κ) × ℝ)} (hs : MeasurableSet S)
    {x : Scales} {L : Scales → ℝ} (hx : converges p L x)
    (hu : ∀ᵐ u ∂m, converges p L (Function.update x 1 u) ∧
      volume (Prod.mk (packet p (Function.update x 1 u)) ⁻¹' S) = 0)
    (w : ℝ) :
    ∀ᵐ u ∂m, (packet p (Function.update x 1 u),w+L (Function.update x 1 u)) ∉ S := by
  let E := fun i => Prod.mk (Function.update (packet p x) 1 i) ⁻¹' S
  let c := fun i => w+L x-noise (p 1) (x 1)-binConditional m (p 1).g log i
  have ha (i : κ) : ∀ᵐ u ∂m, volume (E i) = 0 → log u+c i ∉ E i := by
    by_cases hi : volume (E i) = 0
    · exact (shifted_log_avoids l ((measurable_const.prodMk measurable_id) hs) hi (c i)).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (hi h).elim
  filter_upwards [hu,(ae_ball_iff (p 1).count).mpr (fun i _ => ha i)]
    with u h hh
  obtain ⟨h₁,h₂⟩ := h
  rw [packet_update] at h₂ ⊢
  have he : w+L (Function.update x 1 u) = log u+c ((p 1).g u) := by
    rw [change_first p hx h₁]
    unfold c noise logMean
    ring
  rw [he]
  exact hh _ ((p 1).hg u) h₂

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


variable {m : Measure ℝ} [IsProbabilityMeasure m] {κ : Type*} [MeasurableSpace κ]
    (p : ℕ → Binning m κ) (l : BandLaw m)


include l in
theorem fixed_avoids {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), converges p L x)
    {S : Set ((ℕ → κ) × ℝ)} (hs : MeasurableSet S)
    (hz : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), volume (Prod.mk (packet p x) ⁻¹' S) = 0)
    (w : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), (packet p x,w+L x) ∉ S := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  have hg := resample_letter (fun _ : ℕ => m) 1
  have ha := Measure.ae_ae_of_ae_prod (hg.quasiMeasurePreserving.ae (hc.and hz))
  have ht : MeasurableSet {x | (packet p x,w+L x) ∉ S} :=
    ((packet_m p).prodMk (measurable_const.add hL)) hs.compl
  change ∀ᵐ x ∂P, (packet p x,w+L x) ∉ S
  rw [← show (P.prod m).map (fun z => Function.update z.1 1 z.2) = P from hg.map_eq,
    ae_map_iff hg.measurable.aemeasurable ht]
  apply (Measure.ae_prod_iff_ae_ae (ht.preimage hg.measurable)).mpr
  filter_upwards [hc,ha] with x hx hu
  exact avoid_slices p l hs hx hu w

include l in
theorem full_ac {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m), converges p L x)
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (hf : MeasurePreserving (packet p) (Measure.infinitePi (fun _ => m)) ν)
    (μ₀ q : Measure ℝ) [IsProbabilityMeasure μ₀] [IsFiniteMeasure q] (hq : volume ≪ q) :
    ((Measure.infinitePi (fun _ : ℕ => m)).prod μ₀).map
      (fun z => (packet p z.1,z.2+L z.1)) ≪ ν.prod q := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  have hg : Measurable (fun z : Scales × ℝ => (packet p z.1,z.2+L z.1)) :=
    (hf.measurable.comp measurable_fst).prodMk (measurable_snd.add (hL.comp measurable_fst))
  refine Measure.AbsolutelyContinuous.mk fun S hs hs' => ?_
  have ha : ∀ᵐ z ∂ν.prod q, z ∉ S := ae_iff.mpr (by simpa using hs')
  have hz : ∀ᵐ x ∂P, volume (Prod.mk (packet p x) ⁻¹' S) = 0 := by
    filter_upwards [hf.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod ha)] with x hx
    apply hq
    simpa [Set.preimage] using ae_iff.mp hx
  have ht : ∀ᵐ z ∂μ₀.prod P, (packet p z.2,z.1+L z.2) ∉ S := by
    apply (Measure.ae_prod_iff_ae_ae ((hg.comp measurable_swap) hs.compl)).mpr
    exact ae_of_all _ fun w => fixed_avoids p l hL hc hs hz w
  have hh : ∀ᵐ z ∂P.prod μ₀, (packet p z.1,z.2+L z.1) ∉ S :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht
  rw [Measure.map_apply hg hs]
  simpa [Set.preimage] using ae_iff.mp hh

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

theorem exp_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (ha : μ.map f ≪ volume) :
    μ.map (fun z => exp (f z)) ≪ volume := by
  change μ.map (exp ∘ f) ≪ volume
  rw [← Measure.map_map measurable_exp hf]
  refine Measure.AbsolutelyContinuous.mk fun S hs hz => ?_
  rw [Measure.map_apply measurable_exp hs]
  apply ha
  have he : MeasurableSet (S ∩ Set.Ioi 0) := hs.inter measurableSet_Ioi
  have hn : volume (S ∩ Set.Ioi (0 : ℝ)) = 0 := measure_mono_null Set.inter_subset_left hz
  have hi : volume (log '' (S ∩ Set.Ioi 0)) = 0 := by
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn he
      (fun x hx => (Real.hasDerivAt_log (ne_of_gt hx.2)).hasDerivWithinAt)
      (Real.strictMonoOn_log.monotoneOn.mono Set.inter_subset_right),
      Measure.restrict_eq_zero.mpr hn,lintegral_zero_measure]
  apply measure_mono_null _ hi
  intro x hx
  exact ⟨exp x,⟨hx,exp_pos _⟩,log_exp _⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer
set_option maxHeartbeats 2000000 in
include l in
theorem bin_density_recovery (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ))
    {κ : Type*} [MeasurableSpace κ] [StandardBorelSpace κ] (p : ℕ → Binning m κ)
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Observer.Reports r (packet p) l.a l.d Γ C)
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    (hn : ¬ ∃ q, ∀ x, b.row x = q)
    (hsq : Summable fun k => exp (-2*r.g (r.s k))) :
    ∃ (K : Kernel (ℕ → κ) (Physical A)) (L : Scales → ℝ),
      IsMarkovKernel K ∧ Measurable L ∧
      ν ⊗ₘ K = (b.experiment O q (fun _ => m) μ₀ hq).map (fun z => (packet p z.1.1,z)) ∧
      ∀ᵐ w ∂ν, (K w).map (fun z => z.1.2+L z.1.1) ≪ volume ∧
        (K w).map (fun z => exp (z.1.2+L z.1.1)) ≪ volume ∧
        (∀ᵐ z ∂K w, corrected z (cumMean p w) (z.1.2+L z.1.1)) ∧
        ∀ s : Set ℝ, MeasurableSet s →
        ∃ U : Set (Letters A), MeasurableSet U ∧ InCompletedTail ((K w).map Prod.snd) U ∧
          {z : Physical A | z.1.2+L z.1.1 ∈ s} =ᵐ[K w] Prod.snd ⁻¹' U := by
  obtain ⟨K,hK,ha,hr⟩ := physical_recovery b O μ₀ l r hq hw m₀ v χ hσ hmean hinfo
    hvar hdisp hγ hM hupper hd hχ hg' hdv hΓ hC hm hs hf hn
  obtain ⟨L,hL,hlim⟩ := centered_series p l (packet_narrow p l hs)
    (envelope_series r (by linarith : 0 < Γ) hsq _)
  have hc := centered_fibers p _ (b.scales O q hq (fun _ => m) μ₀) ha hlim
  have hh : (b.experiment O q (fun _ => m) μ₀ hq).map Prod.fst =
      (Measure.infinitePi (fun _ : ℕ => m)).prod μ₀ := Measure.fst_compProd _ _
  have hac := position_density hh hf ha hL
    (fun Q hQ h => full_ac p l hL hlim hf μ₀ Q h)
  refine ⟨K,L,hK,hL,ha,?_⟩
  filter_upwards [hr,hc,hac] with w hw' hc' hdens
  have hz : Measurable (fun z : Physical A => z.1.2 + L z.1.1) :=
    (measurable_snd.comp measurable_fst).add (hL.comp (measurable_fst.comp measurable_fst))
  exact ⟨hdens,exp_density hz hdens,hc',hw' (cumMean p w) _ hz hc'⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {D X Y : Type*} [MeasurableSpace D] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {ν : Measure D}
    {R : X → D} (hr : Measurable R) {K : Kernel D X} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = P.map (fun x => (R x,x)))

omit [IsMarkovKernel K] in
include hr hk in
theorem extend_joint (H : Kernel (D × X) Y) [IsMarkovKernel H] :
    ν ⊗ₘ (K ⊗ₖ H) =
    (P ⊗ₘ H.comap (fun x => (R x,x)) (hr.prodMk measurable_id)).map
      (fun z => (R z.1,z)) := by
  have h : Measurable (fun z : X × Y => (R z.1,z)) :=
    (hr.comp measurable_fst).prodMk measurable_id
  have hg : Measurable (fun x => (R x,x)) := hr.prodMk measurable_id
  ext s hs
  rw [← Measure.compProd_assoc',Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)),hk,
    lintegral_map _ hg,
    Measure.map_apply h hs,Measure.compProd_apply (hs.preimage h)]
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left (hs.preimage (by fun_prop))

include hr hk in
theorem extend_indep (H : Kernel D Y) [IsMarkovKernel H] :
    ν ⊗ₘ (K.prod H) =
    (P ⊗ₘ H.comap R hr).map (fun z => (R z.1,z)) := by
  have e : K.prod H = K ⊗ₖ H.prodMkRight X := by
    ext w s hs
    rw [Kernel.prod_apply,Measure.prod_apply hs,Kernel.compProd_apply hs]
    rfl
  rw [e]
  exact extend_joint hr hk (H.prodMkRight X)

omit [IsMarkovKernel K] in
include hr hk in
theorem extend_obs (H : Kernel X Y) [IsMarkovKernel H] :
    ν ⊗ₘ (K ⊗ₖ H.prodMkLeft D) =
    (P ⊗ₘ H).map (fun z => (R z.1,z)) := by
  exact extend_joint hr hk (H.prodMkLeft D)

variable {κ : Type*} [MeasurableSpace κ] {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ)

def cellLaw (j : ℕ) : Kernel (ℕ → κ) ℝ :=
  (condDistrib id (p j).g m).comap (fun r => r j) (measurable_pi_apply _)

instance cell_markov (j : ℕ) : IsMarkovKernel (cellLaw p j) := by
  unfold cellLaw
  infer_instance

omit [MeasurableSpace κ] in
theorem pkt_refresh (x : Scales) (j : ℕ) (u : ℝ) :
    packet p (Function.update x j u) =
      Function.update (packet p x) j ((p j).g u) := by
  ext i
  by_cases hi : i = j
  · subst i;simp [packet]
  simp [packet,hi]

theorem resample_cell (j : ℕ) (x : Scales)
    {s : Set ((ℕ → κ) × Scales)} (hs : MeasurableSet s) :
    (∫⁻ a, (cellLaw p j (packet p (Function.update x j a)))
      {u | (packet p (Function.update x j a),Function.update (Function.update x j a) j u) ∈ s} ∂m) =
      m {u | (packet p (Function.update x j u),Function.update x j u) ∈ s} := by
  let g := (p j).g
  have hg : Measurable g := bin_m (p j) id
  let E := (fun z : κ × ℝ =>
    (Function.update (packet p x) j z.1,Function.update x j z.2)) ⁻¹' s
  have he : MeasurableSet E :=
    (((measurable_update _).comp measurable_fst).prodMk
      ((measurable_update _).comp measurable_snd)) hs
  have hf := congrArg (fun ν : Measure (κ × ℝ) => ν E)
    (compProd_map_condDistrib (μ:=m) hg.aemeasurable measurable_id.aemeasurable)
  rw [Measure.compProd_apply he,lintegral_map _ hg,Measure.map_apply (hg.prodMk measurable_id) he] at hf
  · simp only [pkt_refresh, Function.update_idem,cellLaw,Kernel.comap_apply,Function.update_self]
    exact hf
  · exact Kernel.measurable_kernel_prodMk_left he


theorem refresh_packet (j : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ => m)) ⊗ₘ
      (cellLaw p j).comap (packet p) (packet_m p)).map
      (fun z => (packet p z.1,Function.update z.1 j z.2)) =
    (Measure.infinitePi (fun _ : ℕ => m)).map (fun x => (packet p x,x)) := by
  have h := resample_letter (fun _ : ℕ => m) j
  let f := fun z : Scales × ℝ => (packet p z.1,Function.update z.1 j z.2)
  have hf : Measurable f := ((packet_m p).comp measurable_fst).prodMk measurable_update'
  have hg : Measurable (fun x => (packet p x,x)) := (packet_m p).prodMk measurable_id
  ext s hs
  have hh := Kernel.measurable_kernel_prodMk_left
    (κ:=(cellLaw p j).comap (packet p) (packet_m p)) (hs.preimage hf)
  rw [Measure.map_apply hf hs,Measure.compProd_apply (hs.preimage hf),
    ← h.lintegral_comp hh,lintegral_prod _ ?_,
    Measure.map_apply hg hs,← h.measure_preimage (hs.preimage hg).nullMeasurableSet,
    Measure.prod_apply ((hs.preimage hg).preimage h.measurable)]
  · exact lintegral_congr fun x => resample_cell p j x hs
  · exact (hh.comp h.measurable).aemeasurable


theorem refresh_product {P : Measure Scales} (q : ℕ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (q j)]
    (h : ∀ j, (P.prod (q j)).map (fun z => Function.update z.1 j z.2) = P)
    [IsProbabilityMeasure P] : P = Measure.infinitePi q := by
  apply Measure.eq_infinitePi
  intro s t ht
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let f := fun z : Scales × ℝ => Function.update z.1 j z.2
    have hm : Measurable f := measurable_update'
    have he : f ⁻¹' Set.pi (↑(insert j s)) t = Set.pi (↑s) t ×ˢ t j := by
      ext z
      change (∀ i ∈ insert j s, f z i ∈ t i) ↔ (∀ i ∈ s, z.1 i ∈ t i) ∧ z.2 ∈ t j
      constructor
      · intro ha
        refine ⟨?_,by simpa [f] using ha j (mem_insert_self _ _)⟩
        intro i hi
        have hne : i ≠ j := by rintro rfl; contradiction
        simpa [f,hne] using ha i (mem_insert_of_mem hi)
      rintro ⟨ha,hb⟩ i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa [f] using hb
      have hne : i ≠ j := by rintro rfl; contradiction
      simpa [f,hne] using ha i hi
    rw [← h j,Measure.map_apply hm (MeasurableSet.pi (countable_toSet _) (fun i _ => ht i)),
      he,Measure.prod_prod,ih,prod_insert hj,mul_comm]

theorem conditional_scales {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {K : Kernel (ℕ → κ) Scales} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = (Measure.infinitePi (fun _ : ℕ => m)).map (fun x => (packet p x,x))) :
    ∀ᵐ w ∂ν, K w = Measure.infinitePi (fun j => cellLaw p j w) := by
  have h (j : ℕ) : ∀ᵐ w ∂ν,
      ((K w).prod (cellLaw p j w)).map (fun z => Function.update z.1 j z.2) = K w := by
    let f := fun z : Scales × ℝ => Function.update z.1 j z.2
    have hm : Measurable f := measurable_update'
    have he : ν ⊗ₘ (K.prod (cellLaw p j)).map f = ν ⊗ₘ K := by
      rw [Measure.compProd_map hm,extend_indep (packet_m p) hk,
        Measure.map_map (measurable_id.prodMap hm)
        (show Measurable (fun z : Scales × ℝ => (packet p z.1,z)) from
          ((packet_m p).comp measurable_fst).prodMk measurable_id),hk]
      exact refresh_packet p j
    filter_upwards [Kernel.ae_eq_of_compProd_eq he] with w hw
    rwa [Kernel.map_apply _ hm,Kernel.prod_apply] at hw
  filter_upwards [ae_all_iff.mpr h] with w hw
  exact refresh_product _ hw

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {κ : Type*} [MeasurableSpace κ] {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ)


theorem cell_ac [StandardBorelSpace κ] (j : ℕ)
    {ν : Measure (ℕ → κ)} (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ => m) ν) :
    ∀ᵐ w ∂ν, cellLaw p j w ≪ m := by
  let g := (p j).g
  have hg : Measurable g := bin_m (p j) id
  have hp (i : κ) : ∀ᵐ x ∂m, g x = i → m.map g {i} ≠ 0 := by
    by_cases hi : m.map g {i} = 0
    · rw [Measure.map_apply hg (measurableSet_singleton _)] at hi
      filter_upwards [show ∀ᵐ x ∂m, x ∉ g ⁻¹' {i} from ae_iff.mpr (by simp only [not_not]; exact hi)] with x hx h'
      exact (hx h').elim
    exact ae_of_all _ fun _ _ => hi
  have h : ∀ᵐ x ∂m, m.map g {g x} ≠ 0 := by
    filter_upwards [(ae_ball_iff (p j).count).mpr (fun i _ => hp i)] with x hx
    exact hx _ ((p j).hg x) rfl
  have hw : ∀ᵐ w ∂ν, m.map g {w j} ≠ 0 := by
    rw [← hf.map_eq]
    let S := {i ∈ (p j).T | m.map g {i} ≠ 0}
    have hs : MeasurableSet S := ((p j).count.mono (show S ⊆ (p j).T from fun _ hi => hi.1)).measurableSet
    have hh : ∀ᵐ w ∂(Measure.infinitePi (fun _ : ℕ => m)).map (packet p), w j ∈ S := by
      rw [ae_map_iff hf.measurable.aemeasurable (hs.preimage (measurable_pi_apply j))]
      filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ => m) j).quasiMeasurePreserving.ae h] with x hx
      exact ⟨(p j).hg _,hx⟩
    exact hh.mono fun _ hw => hw.2
  filter_upwards [hw] with w hw'
  refine Measure.AbsolutelyContinuous.mk fun S hs hS => ?_
  change condDistrib id g m (w j) S = 0
  rw [condDistrib_apply_of_ne_zero hg measurable_id _ hw',
    Measure.map_apply (hg.prodMk measurable_id) ((measurableSet_singleton _).prod hs),
    measure_mono_null (show (fun x => (g x,id x)) ⁻¹' ({w j} ×ˢ S) ⊆ S from
      fun _ hx => hx.2) hS,mul_zero]

theorem fiber_product {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (H : Kernel (Scales × ℝ) Y) [IsMarkovKernel H]
    {K : Kernel (ℕ → κ) ((Scales × ℝ) × Y)} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = (((Measure.infinitePi (fun _ : ℕ => m)).prod μ) ⊗ₘ H).map
      (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂ν, K w = (Measure.infinitePi (fun j => cellLaw p j w)).prod μ ⊗ₘ H := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  let J := condDistrib id (packet p) P
  have hJ : ν ⊗ₘ J = P.map (fun x => (packet p x,x)) := by
    rw [← hf.map_eq]
    exact compProd_map_condDistrib hf.measurable.aemeasurable measurable_id.aemeasurable
  let T := J.prod (Kernel.const (ℕ → κ) μ)
  have hT : ν ⊗ₘ T = (P.prod μ).map (fun z => (packet p z.1,z)) := by
    rw [← Measure.compProd_const]
    exact extend_indep hf.measurable hJ (Kernel.const (ℕ → κ) μ)
  have hR : Measurable (fun z : Scales × ℝ => packet p z.1) := hf.measurable.comp measurable_fst
  have he := Kernel.ae_eq_of_compProd_eq (hk.trans (extend_obs hR hT H).symm)
  filter_upwards [he,conditional_scales p hJ] with w hw hw'
  rw [hw,Kernel.compProd_apply_eq_compProd_sectR]
  unfold T
  rw [Kernel.prod_apply,Kernel.const_apply,hw']
  rfl

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ)


variable (l : BandLaw m) (q : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (q i)]

include l in
theorem tail_transfer {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂Measure.infinitePi q, converges p L x)
    (ha : q 1 ≪ m)
    {S : Set (Scales × ℝ)} (hs : MeasurableSet S)
    (hz : ∀ᵐ x ∂Measure.infinitePi q, volume (Prod.mk x ⁻¹' S) = 0)
    (ht : ∀ (x : Scales) u t, (Function.update x 1 u,t) ∈ S → (x,t) ∈ S)
    (w : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi q, (x,w+L x) ∉ S := by
  let P := Measure.infinitePi q
  have hg := resample_letter q 1
  have hu := Measure.ae_ae_of_ae_prod (hg.quasiMeasurePreserving.ae hc)
  have hm : MeasurableSet {x | (x,w+L x) ∉ S} :=
    (measurable_id.prodMk (measurable_const.add hL)) hs.compl
  change ∀ᵐ x ∂P, (x,w+L x) ∉ S
  rw [← show (P.prod (q 1)).map (fun z => Function.update z.1 1 z.2) = P from hg.map_eq,
    ae_map_iff hg.measurable.aemeasurable hm]
  apply (Measure.ae_prod_iff_ae_ae (hm.preimage hg.measurable)).mpr
  filter_upwards [hc,hz,hu] with x hx hx' hu'
  let c := fun i => w+L x-noise (p 1) (x 1)-binConditional m (p 1).g log i
  have hn (i : κ) : ∀ᵐ u ∂q 1, log u+c i ∉ Prod.mk x ⁻¹' S :=
    ha.ae_le (shifted_log_avoids l (hs.preimage measurable_prodMk_left) hx' (c i))
  filter_upwards [hu',(ae_ball_iff (p 1).count).mpr (fun i _ => hn i)] with u hh h
  have he : w+L (Function.update x 1 u) = log u+c ((p 1).g u) := by
    rw [change_first p hx hh]
    unfold c noise logMean
    ring
  change (Function.update x 1 u,w+L (Function.update x 1 u)) ∉ S
  rw [he]
  exact fun e => h _ ((p 1).hg u) (ht _ _ _ e)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def clean (n : ℕ) (x : Scales) : Scales := fun j => if j ≤ n then 1 else x j

def rebuild (c : ℕ → ℝ) (n : ℕ) (z : Scales × ℝ) : Scales × ℝ :=
  (clean n z.1,z.2 - limsup (fun j => total (clean n z.1) j - c j) atTop)

theorem rebuild_m (c : ℕ → ℝ) (n : ℕ) : Measurable (rebuild c n) := by
  have hm : Measurable (clean n) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j ≤ n
    · simp only [clean,ite_eq_left h];exact measurable_const
    simp only [clean,ite_eq_right h];exact measurable_pi_apply _
  have ht (j : ℕ) : Measurable (fun z : Scales × ℝ => total (clean n z.1) j - c j) :=
    (Finset.measurable_fun_sum _ (fun i _ =>
      measurable_log.comp ((measurable_pi_apply i).comp (hm.comp measurable_fst)))).sub measurable_const
  exact (hm.comp measurable_fst).prodMk (measurable_snd.sub (Measurable.limsup ht))

theorem clean_total (x : Scales) {n j : ℕ} (hj : n ≤ j) :
    total (clean n x) j = total x j - total x n := by
  have h : total x n =
      ∑ i ∈ Icc 1 j, (log (x i) - log (clean n x i)) := by
    symm
    refine (sum_subset (show Icc 1 n ⊆ Icc 1 j from fun i hi =>
      mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hj⟩) ?_).symm.trans ?_
    · intro i hi hh
      have hh' : ¬i ≤ n := fun he => hh (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,he⟩)
      simp [clean,hh']
    exact sum_congr rfl fun i hi => by simp [clean,(mem_Icc.mp hi).2]
  rw [h,sum_sub_distrib]
  unfold total
  ring

theorem rebuild_phase {x : Scales} {w t B : ℝ} (hx : goodPath B x)
    {c : ℕ → ℝ} (hc : Tendsto (fun j => w+total x j-c j) atTop (𝓝 t))
    {n j : ℕ} (hj : n ≤ j) :
    productPhase (rebuild c n (x,t)).1 (rebuild c n (x,t)).2 j = productPhase x w j := by
  have hd : Tendsto (fun k => total (clean n x) k - c k) atTop (𝓝 (t-(w+total x n))) := by
    apply (hc.sub_const (w+total x n)).congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [clean_total x hk]
    ring
  have hg : goodPath B (clean n x) := by
    intro i hi
    unfold clean
    split
    · simpa using (abs_nonneg _).trans (hx i hi).2
    exact hx i hi
  unfold rebuild
  dsimp only
  rw [prod_phase_exp hg,prod_phase_exp hx,hd.limsup_eq]
  congr 1
  change t - (t - (w + total x n)) + total (clean n x) j = w + total x j
  rw [clean_total x hj]
  ring

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

def stable (F : Set (Scales × ℝ)) :=
  ∀ (n : ℕ) (x y : Scales) (t : ℝ), (∀ i ≥ n, x i = y i) →
    ((x,t) ∈ F ↔ (y,t) ∈ F)

theorem certain {A : Type*} [MeasurableSpace A] (q : ℕ → Measure A)
    [∀ i, IsProbabilityMeasure (q i)] {U : Set (Letters A)}
    (ht : InCompletedTail (Measure.infinitePi q) U) :
    ∀ᵐ y ∂Measure.infinitePi q, y ∈ U ↔ 0 < Measure.infinitePi q U := by
  rcases tail_trivial_of_ac q _ (Measure.AbsolutelyContinuous.rfl) U ht with h|h
  · filter_upwards [show ∀ᵐ y ∂Measure.infinitePi q, y ∉ U from ae_iff.mpr (by simp only [not_not]; exact h)] with y hy
    simp [h,hy]
  have he : ∀ᵐ y ∂Measure.infinitePi q, y ∈ U := ae_iff.mpr h
  have hh : Measure.infinitePi q U = 1 := by
    rw [measure_congr (show U =ᵐ[Measure.infinitePi q] Set.univ from he.mono fun _ hy =>
      propext ⟨fun _ => trivial,fun _ => hy⟩),measure_univ]
  exact he.mono fun _ hy => iff_of_true hy (by simp [hh])

theorem section_tail {F : Set (Scales × ℝ)} (hm : MeasurableSet F)
    (hs : stable F) (P : Measure Scales) (t : ℝ) :
    InCompletedTail P {x | (x,t) ∈ F} := by
  intro n
  let restore := fun x : Scales => (fun j : ℕ => x (j-n))
  have hr : Measurable restore := Measurable.of_eval fun j => measurable_pi_apply (j-n)
  refine ⟨(fun x => (restore x,t)) ⁻¹' F,hm.preimage (hr.prodMk measurable_const),?_⟩
  exact ae_of_all _ fun x => propext (hs n x (restore (dropLetters n x)) t fun i hi => by
    simp [restore,dropLetters,Nat.add_sub_of_le hi])

theorem section_event (q : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (q i)]
    {F : Set (Scales × ℝ)} (hm : MeasurableSet F) (hs : stable F) :
    ∃ E : Set ℝ, MeasurableSet E ∧ ∀ᵐ x ∂Measure.infinitePi q,
      ∀ᵐ t ∂volume, (x,t) ∈ F ↔ t ∈ E := by
  let P := Measure.infinitePi q
  let E := {t : ℝ | 0 < P {x | (x,t) ∈ F}}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_right hm)
  refine ⟨E,hE,?_⟩
  have h : ∀ᵐ z ∂(volume : Measure ℝ).prod P, (z.2,z.1) ∈ F ↔ z.1 ∈ E := by
    have h₁ : MeasurableSet {z : ℝ × Scales | (z.2,z.1) ∈ F ↔ z.1 ∈ E} :=
      by
        convert ((measurable_swap hm).inter (measurable_fst hE)).union
          ((measurable_swap hm).compl.inter (measurable_fst hE).compl) using 1
        ext z
        simp [Set.mem_preimage]
        tauto
    apply (Measure.ae_prod_iff_ae_ae h₁).mpr
    exact ae_of_all _ fun t => certain q (section_tail hm hs _ t)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ)


variable (l : BandLaw m) (q : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (q i)]


include l in
theorem stable_result {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂Measure.infinitePi q, converges p L x)
    (ha : q 1 ≪ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F : Set (Scales × ℝ)} (hm : MeasurableSet F) (hs : stable F) :
    ∃ E : Set ℝ, MeasurableSet E ∧ ∀ᵐ z ∂(Measure.infinitePi q).prod μ,
      (z.1,z.2+L z.1) ∈ F ↔ z.2+L z.1 ∈ E := by
  obtain ⟨E,hE,he⟩ := section_event q hm hs
  let S := {z : Scales × ℝ | ¬ (z ∈ F ↔ z.2 ∈ E)}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : Scales × ℝ | z ∈ F ↔ z.2 ∈ E}ᶜ
    apply MeasurableSet.compl
    convert (hm.inter (measurable_snd hE)).union
      (hm.compl.inter (measurable_snd hE).compl) using 1
    ext z
    simp [Set.mem_preimage]
    tauto
  have hz : ∀ᵐ x ∂Measure.infinitePi q, volume (Prod.mk x ⁻¹' S) = 0 :=
    he.mono fun _ hx => ae_iff.mp hx
  have ht : ∀ (x : Scales) u t, (Function.update x 1 u,t) ∈ S → (x,t) ∈ S := by
    intro x u t h e
    exact h ((hs 2 _ x t (fun i hi => Function.update_of_ne (by omega : i ≠ 1) _ _)).trans e)
  have h : ∀ᵐ z ∂μ.prod (Measure.infinitePi q), (z.2,z.1+L z.2) ∉ S := by
    have hg : Measurable (fun z : ℝ × Scales => (z.2,z.1+L z.2)) :=
      measurable_snd.prodMk (measurable_fst.add (hL.comp measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae (hg hS.compl)).mpr
    exact ae_of_all _ fun w => tail_transfer p l q hL hc ha hS hz ht w
  refine ⟨E,hE,?_⟩
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h] with z hz'
  exact not_not.mp hz'

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)

def cOut (hq : ∀ j ∈ O, q j = b.ref) :=
  channelKernel (b.law O q) (b.law_measurable O q hq)

instance cOut_markov : IsMarkovKernel (cOut b O hq) := by
  unfold cOut
  infer_instance

theorem event_model {c : ℕ → ℝ} {B : ℝ}
    (P : Measure (Scales × ℝ)) [IsProbabilityMeasure P]
    (Z : Scales × ℝ → ℝ) (hm : Measurable Z)
    (hg : ∀ᵐ z ∂P, goodPath B z.1)
    (hc : ∀ᵐ z ∂P, Tendsto (fun j => z.2 + total z.1 j - c j) atTop (𝓝 (Z z)))
    {U : Set (Letters A)} (ht : InCompletedTail ((P ⊗ₘ cOut b O hq).map Prod.snd) U) :
    ∃ F : Set (Scales × ℝ), MeasurableSet F ∧ stable F ∧
      ∀ᵐ z ∂P ⊗ₘ cOut b O hq, (z.1.1,Z z.1) ∈ F ↔ z.2 ∈ U := by
  let H := cOut b O hq
  choose D hd he using ht
  let T := fun n => dropLetters n ⁻¹' D n
  have hd' (n : ℕ) : Measurable (dropLetters (A:=A) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (n+i)
  let V := fun n => {z : Scales × ℝ | 0 < H (rebuild c n z) (T n)}
  have hv (n : ℕ) : MeasurableSet (V n) :=
    measurableSet_lt measurable_const
      ((Kernel.measurable_coe H ((hd n).preimage (hd' n))).comp (rebuild_m c n))
  let F := limsup V atTop
  have hF : MeasurableSet F := MeasurableSet.measurableSet_limsup hv
  refine ⟨F,hF,?_,?_⟩
  · intro n x y t hxy
    unfold F
    rw [mem_limsup_iff_frequently_mem,mem_limsup_iff_frequently_mem]
    apply frequently_congr
    filter_upwards [eventually_ge_atTop n] with k hk
    have heq : clean k x = clean k y := by
      ext j
      by_cases hj : j ≤ k
      · simp [clean,hj]
      simp [clean,hj,hxy j (by omega)]
    change (0 < H (rebuild c k (x,t)) (T k)) ↔ (0 < H (rebuild c k (y,t)) (T k))
    simp [rebuild,heq]
  have htail : ∀ᵐ z ∂P, ∀ n, U =ᵐ[H z] T n := by
    apply ae_all_iff.mpr
    intro n
    exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_snd.aemeasurable (he n))
  have ht' : MeasurableSet {z : Physical A | (z.1.1,Z z.1) ∈ F ↔ z.2 ∈ T 0} := by
    have ha : MeasurableSet ((fun z : Physical A => (z.1.1,Z z.1)) ⁻¹' F) := hF.preimage ((measurable_fst.comp measurable_fst).prodMk (hm.comp measurable_fst))
    have hb : MeasurableSet ((Prod.snd : Physical A → _) ⁻¹' T 0) := ((hd 0).preimage (hd' 0)).preimage measurable_snd
    convert (ha.inter hb).union (ha.compl.inter hb.compl) using 1
    ext z
    simp [Set.mem_preimage,T]
    tauto
  have hu : ∀ᵐ z ∂P ⊗ₘ H, (z.1.1,Z z.1) ∈ F ↔ z.2 ∈ T 0 := by
    apply Measure.ae_compProd_of_ae_ae ht'
    filter_upwards [hg,hc,htail] with z hz hz' hz''
    have hu : InCompletedTail (Measure.infinitePi (b.law O q z)) U :=
      fun n => ⟨D n,hd n,hz'' n⟩
    have heq (n : ℕ) : H (rebuild c n (z.1,Z z)) (T n) = H z U := by
      have h : ∀ j ≥ n, b.law O q (rebuild c n (z.1,Z z)) j = b.law O q z j := by
        intro j hj
        unfold Rows.law
        rw [rebuild_phase hz hz' hj]
      have h' := congrArg (fun μ : Measure (Letters A) => μ (D n))
        (suffix_same _ _ n h)
      simp only [Measure.map_apply (hd' n) (hd n)] at h'
      exact h'.trans (measure_congr (hz'' n).symm)
    filter_upwards [certain _ hu,hz'' 0] with y hy hy'
    change ((z.1,Z z) ∈ limsup V atTop ↔ y ∈ T 0)
    rw [mem_limsup_iff_frequently_mem,← hy',hy]
    simp only [V,Set.mem_ofPred_eq,heq,frequently_const]
    rfl
  filter_upwards [hu,ae_of_ae_map measurable_snd.aemeasurable (he 0)] with z hz hz'
  exact hz.trans (iff_of_eq hz'.symm)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)


variable {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ) (l : BandLaw m) (μ : Measure ℝ) [IsProbabilityMeasure μ]

include l in
theorem upper_fiber (d : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (d i)]
    {L : Scales → ℝ} (hL : Measurable L)
    (hc : ∀ᵐ x ∂Measure.infinitePi d, converges p L x)
    (ha : d 1 ≪ m) (hg : ∀ᵐ x ∂Measure.infinitePi d, goodPath l.H x)
    (c : ℕ → ℝ)
    (hlim : ∀ᵐ z ∂(Measure.infinitePi d).prod μ ⊗ₘ cOut b O hq,
      corrected z c (z.1.2+L z.1.1)) {U : Set (Letters A)}
    (ht : InCompletedTail (((Measure.infinitePi d).prod μ ⊗ₘ cOut b O hq).map Prod.snd) U) :
    ∃ E : Set ℝ, MeasurableSet E ∧
      {z : Physical A | z.1.2+L z.1.1 ∈ E} =ᵐ[(Measure.infinitePi d).prod μ ⊗ₘ cOut b O hq]
        Prod.snd ⁻¹' U := by
  let P := (Measure.infinitePi d).prod μ
  let H := cOut b O hq
  let Z := fun z : Scales × ℝ => z.2 + L z.1
  have hm : Measurable Z := measurable_snd.add (hL.comp measurable_fst)
  have hx : ∀ᵐ z ∂P, Tendsto (fun j => z.2 + total z.1 j - c j) atTop (𝓝 (Z z)) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hlim] with z hz
    exact hz.exists.choose_spec
  obtain ⟨F,hF,hs,hf⟩ := event_model b O hq P Z hm
    (measurePreserving_fst.quasiMeasurePreserving.ae hg) hx ht
  obtain ⟨E,hE,he⟩ := stable_result p l d hL hc ha μ hF hs
  have h : MeasurePreserving Prod.fst (P ⊗ₘ H) P :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  refine ⟨E,hE,?_⟩
  filter_upwards [hf,h.quasiMeasurePreserving.ae he] with z hz hz'
  exact propext (hz'.symm.trans hz)

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical
open SequenceLaw FilterChain RowModel Rows
variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I]
    {m : Measure ℝ} [IsProbabilityMeasure m]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (l : BandLaw m)

open Endpoint Observer
set_option maxHeartbeats 2000000 in
include l in
theorem bin_tail_equality (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {B : ℝ} (hw : ∀ᵐ w ∂μ₀, |w| ≤ B)
    (m₀ v χ : ℝ) {σ : ℝ} (hσ : 0 < σ) (hmean : χ = ∫ t, log t ∂m)
    (hinfo : (∫ t, t ∂infoLaw b (weights b)) = m₀)
    (hvar : (∫ x, (log x - χ)^2 ∂m) = σ^2)
    (hdisp : (∫ y, (y-m₀)^2 ∂infoLaw b (weights b)) = v)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hupper : ∀ y, log (1/b.ref.real {y}) ≤ M)
    (hd : 4*r.δ*(1+χ+M) < χ-γ) (hχ : γ < χ) (hg' : ∀ j : ℕ, r.g j ≤ γ*j)
    (hdv : ¬ Summable (maskedMass r O m₀ v χ σ))
    {κ : Type*} [MeasurableSpace κ] [StandardBorelSpace κ] (p : ℕ → Binning m κ)
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    {Γ C : ℝ} (hΓ : χ < Γ) (hC : 0 < C) (hm : Monotone (r.g ∘ r.s))
    (hs : Observer.Reports r (packet p) l.a l.d Γ C)
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    (hn : ¬ ∃ q, ∀ x, b.row x = q)
    (hsq : Summable fun k => exp (-2*r.g (r.s k))) :
    ∃ (K : Kernel (ℕ → κ) (Physical A)) (L : Scales → ℝ),
      IsMarkovKernel K ∧ Measurable L ∧
      ν ⊗ₘ K = (b.experiment O q (fun _ => m) μ₀ hq).map (fun z => (packet p z.1.1,z)) ∧
      ∀ᵐ w ∂ν, (K w).map (fun z => z.1.2+L z.1.1) ≪ volume ∧
        (K w).map (fun z => exp (z.1.2+L z.1.1)) ≪ volume ∧
        (∀ᵐ z ∂K w, corrected z (cumMean p w) (z.1.2+L z.1.1)) ∧
        (∀ U : Set (Letters A), InCompletedTail ((K w).map Prod.snd) U →
          ∃ E : Set ℝ, MeasurableSet E ∧
            {z : Physical A | z.1.2+L z.1.1 ∈ E} =ᵐ[K w] Prod.snd ⁻¹' U) ∧
        ∀ s : Set ℝ, MeasurableSet s →
        ∃ U : Set (Letters A), MeasurableSet U ∧ InCompletedTail ((K w).map Prod.snd) U ∧
          {z : Physical A | z.1.2+L z.1.1 ∈ s} =ᵐ[K w] Prod.snd ⁻¹' U := by
  obtain ⟨K,hK,ha,hr⟩ := physical_recovery b O μ₀ l r hq hw m₀ v χ hσ hmean hinfo
    hvar hdisp hγ hM hupper hd hχ hg' hdv hΓ hC hm hs hf hn
  obtain ⟨L,hL,hlim⟩ := centered_series p l (packet_narrow p l hs)
    (envelope_series r (by linarith : 0 < Γ) hsq _)
  have hc := centered_fibers p _ (b.scales O q hq (fun _ => m) μ₀) ha hlim
  have hh : (b.experiment O q (fun _ => m) μ₀ hq).map Prod.fst =
      (Measure.infinitePi (fun _ : ℕ => m)).prod μ₀ := Measure.fst_compProd _ _
  have hac := position_density hh hf ha hL
    (fun Q hQ h => full_ac p l hL hlim hf μ₀ Q h)
  let P := Measure.infinitePi (fun _ : ℕ => m)
  let J := condDistrib id (packet p) P
  have hJ : ν ⊗ₘ J = P.map (fun x => (packet p x,x)) := by
    rw [← hf.map_eq]
    exact compProd_map_condDistrib hf.measurable.aemeasurable measurable_id.aemeasurable
  have hj : MeasurePreserving Prod.snd (ν ⊗ₘ J) P := by
    refine ⟨measurable_snd,?_⟩
    rw [hJ,Measure.map_map measurable_snd (show Measurable (fun x => (packet p x,x)) from
      hf.measurable.prodMk measurable_id)]
    exact Measure.map_id
  have hgp : ∀ᵐ x ∂P, goodPath l.H x := by
    have h (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => m) i).quasiMeasurePreserving.ae l.positive
    filter_upwards [ae_all_iff.mpr h] with x hx i _
    exact hx i
  have hscl := Measure.ae_ae_of_ae_compProd (hj.quasiMeasurePreserving.ae (hlim.and hgp))
  have hprod := fiber_product p hf μ₀ (cOut b O hq) ha
  refine ⟨K,L,hK,hL,ha,?_⟩
  filter_upwards [hr,hc,hac,hprod,conditional_scales p hJ,hscl,cell_ac p 1 hf]
    with w hw' hc' hdens hpr hj' hsc hac'
  have hz : Measurable (fun z : Physical A => z.1.2 + L z.1.1) :=
    (measurable_snd.comp measurable_fst).add (hL.comp (measurable_fst.comp measurable_fst))
  refine ⟨hdens,exp_density hz hdens,hc',?_,hw' (cumMean p w) _ hz hc'⟩
  rw [hpr] at hc' ⊢
  rw [hj'] at hsc
  intro U hU
  exact upper_fiber b O hq p l μ₀ (fun j => cellLaw p j w) hL
    (hsc.mono fun _ h => h.1) hac' (hsc.mono fun _ h => h.2) (cumMean p w) hc' hU

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

/-- A local slope forces values separated at the scale of the horizontal displacement. -/
theorem slope_separation {u v a b d ε : ℝ} (_he : 0 < ε)
    (h : |b-a-d*(v-u)| ≤ 2*|v-u|^2) (hd : ε < |d|) (hne : |v-u| ≤ ε/4) :
    ε/2*|v-u| ≤ |a|+|b| := by
  have ht : |d| *|v-u| ≤ |b-a|+|b-a-d*(v-u)| := by
    rw [← abs_mul]
    simpa using abs_sub (b-a) (b-a-d*(v-u))
  have h' := mul_le_mul_of_nonneg_right hne (abs_nonneg (v-u))
  linarith [abs_sub b a,mul_le_mul_of_nonneg_right hd.le (abs_nonneg (v-u)),
    show |v-u|^2 ≤ ε/4*|v-u| by nlinarith]

theorem slope_cover (B ε : ℝ) (he : 0 < ε) :
    ∃ s : Finset ℝ, ∀ u : ℝ, |u| ≤ B → ∃ t ∈ s, |u-t| < ε/8 := by
  obtain ⟨s,_,hf,h⟩ := isCompact_Icc (a := -B) (b := B) |>.finite_cover_balls
    (by linarith : 0 < ε/8)
  refine ⟨hf.toFinset,fun u hu => ?_⟩
  obtain ⟨t,ht,hd⟩ := Set.mem_iUnion₂.mp (h (abs_le.mp hu))
  exact ⟨t,hf.mem_toFinset.mpr ht,by simpa [Metric.mem_ball,Real.dist_eq] using hd⟩

def dispersed (q : Measure ℝ) (w K : ℝ) :=
  ∀ t δ : ℝ, 0 < δ → q.real {x | |log x-t| ≤ δ*w} ≤ K*δ

theorem concentrated_bad (q : Measure ℝ) [IsProbabilityMeasure q] {w K : ℝ}
    (hq : dispersed q w K) (hK : 0 ≤ K)
    {B ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (s : Finset ℝ) (hs : ∀ u : ℝ, |u| ≤ B → ∃ t ∈ s, |u-t| < ε/8)
    (f g : ℝ → ℝ)
    (ht : ∀ x y, |f y-f x-g x*(log y-log x)| ≤ 2*|log y-log x|^2) :
    q.real {x | |log x| ≤ B ∧ ε < |g x| ∧ |f x| ≤ ε/4*(δ*w)} ≤ s.card * (K*δ) := by
  let A := {x | |log x| ≤ B ∧ ε < |g x| ∧ |f x| ≤ ε/4*(δ*w)}
  let V := fun t => {x ∈ A | |log x-t| < ε/8}
  have ha : A ⊆ ⋃ t ∈ s, V t := by
    intro x hx
    obtain ⟨t,ht,hx'⟩ := hs _ hx.1
    exact Set.mem_iUnion₂.mpr ⟨t,ht,hx,hx'⟩
  refine (measureReal_mono (μ:=q) ha (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s V).trans ?_)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  rcases (V t).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,measureReal_empty];positivity
  refine le_trans (measureReal_mono (μ:=q) ?_ (measure_ne_top _ _)) (hq (log x) δ hd)
  intro y hy
  have hn : |log y-log x| ≤ ε/4 := by
    linarith [abs_sub_le (log y) t (log x),abs_sub_comm t (log x),hx.2,hy.2]
  have hl := slope_separation he (ht x y) hx.1.2.1 hn
  apply le_of_mul_le_mul_left _ (by linarith : 0 < ε/2)
  linarith [hx.1.2.2,hy.1.2.2]

theorem slope_energy (q : Measure ℝ) [IsProbabilityMeasure q]
    {B M ε r : ℝ} (he : 0 < ε) (hr : 0 < r) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂q, |log x| ≤ B)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => f x ^ 2) q)
    (hd : ∀ x, |g x| ≤ M)
    (h : 3*ε ≤ |∫ x, g x ∂q|)
    (ha : q.real {x | |log x| ≤ B ∧ ε < |g x| ∧ |f x| ≤ r} * M ≤ ε) :
    ε*r^2 ≤ M*(∫ x, f x ^ 2 ∂q) := by
  let A := {x | |log x| ≤ B ∧ ε < |g x| ∧ |f x| ≤ r}
  have hm : MeasurableSet A :=
    (measurableSet_le ((continuous_abs.measurable).comp measurable_log) measurable_const).inter
      ((measurableSet_lt measurable_const ((continuous_abs.measurable).comp hg)).inter
        (measurableSet_le ((continuous_abs.measurable).comp hf) measurable_const))
  let G := A.indicator (fun _ => M)
  have hG : Integrable G q := (integrable_const M).indicator hm
  have heG : (∫ x, G x ∂q) ≤ ε := by
    unfold G
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
    exact ha
  have hh : Integrable g q := (integrable_const M).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hd x)
  have ha' : (∫ x, |g x| *r^2 ∂q) ≤ ∫ x, (ε+G x)*r^2 + M*(f x)^2 ∂q := by
    refine integral_mono_ae (hh.abs.mul_const _) (((integrable_const _).add hG).mul_const _ |>.add
      (hi.const_mul _)) ?_
    filter_upwards [hb] with x hx
    have hn : 0 ≤ G x := Set.indicator_nonneg (fun _ _ => hM) _
    have hp : 0 ≤ M*(f x)^2 := by positivity
    by_cases hu : ε < |g x|
    · by_cases hv : |f x| ≤ r
      · rw [show G x = M from Set.indicator_of_mem (show x ∈ A from ⟨hx,hu,hv⟩) _]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith [hd x]) (by positivity)) hp
      have hr' : r^2 ≤ f x ^ 2 := by nlinarith [sq_abs (f x),lt_of_not_ge hv]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul (hd x) hr' (by positivity) hM)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hp
  have ii : Integrable (fun x => (ε+G x)*r^2) q :=
    ((integrable_const _).add hG).mul_const _
  rw [integral_mul_const,integral_add ii
    (hi.const_mul _),integral_mul_const,integral_add (integrable_const _) hG,integral_const,
    probReal_univ,one_smul,integral_const_mul] at ha'
  have ht : |∫ x, g x ∂q| ≤ ∫ x, |g x| ∂q := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g (μ:=q)
  linarith [mul_le_mul_of_nonneg_right (h.trans ht) (sq_nonneg r),
    mul_le_mul_of_nonneg_right heG (sq_nonneg r)]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

set_option maxHeartbeats 1000000 in
theorem slope_vanish (q : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (q n)]
    {w : ℕ → ℝ} {K B M d : ℝ} (hw : ∀ n, 0 < w n) (hK : 0 ≤ K)
    (hq : ∀ n, dispersed (q n) (w n) K) (hM : 0 ≤ M)
    (hb : ∀ n, ∀ᵐ x ∂q n, |log x| ≤ B)
    (hdv : ¬ Summable (fun n => w n ^ 2)) (f g : ℕ → ℝ → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hi : ∀ n, Integrable (fun x => f n x ^ 2) (q n))
    (hs : Summable (fun n => ∫ x, f n x ^ 2 ∂q n))
    (hd : ∀ᶠ n in atTop, (∫ x, g n x ∂q n) = d ∧ (∀ x, |g n x| ≤ M) ∧
      ∀ x y, |f n y-f n x-g n x*(log y-log x)| ≤ 2*|log y-log x|^2) : d = 0 := by
  by_contra h
  let ε := |d| / 3
  have he : 0 < ε := div_pos (abs_pos.mpr h) (by norm_num)
  obtain ⟨s,hc⟩ := slope_cover B ε he
  let δ := ε / (s.card*K*M+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : s.card*(K*δ)*M ≤ ε := by
    have hy := div_mul_cancel₀ ε (show (s.card:ℝ)*K*M+1 ≠ 0 by positivity)
    change δ * _ = _ at hy
    linarith
  let a := ε * (ε/4*δ)^2
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  apply hdv
  apply (summable_nat_add_iff N).mp
  have hsum := (summable_nat_add_iff N).mpr (hs.mul_left (M/a))
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hsum
  let j := n+N
  obtain ⟨hd',hm,ht⟩ := hN j (Nat.le_add_left _ _)
  have hl := concentrated_bad (q j) (hq j) hK he hδ s hc (f j) (g j) ht
  have hx := slope_energy (q j) he (show 0 < ε/4*(δ*w j) from by have := hw j;positivity)
    hM (hb j) _ _ (hf j) (hg j) (hi j) hm
    (by rw [hd'];unfold ε;linarith) ((mul_le_mul_of_nonneg_right hl hM).trans hδ')
  change w j ^ 2 ≤ M / a * (∫ x, f j x ^ 2 ∂q j)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  unfold a
  linarith

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

set_option maxHeartbeats 1000000 in
theorem projection_budget {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hi : iIndepFun Y μ) (ht : ∀ n, MemLp (Y n) 2 μ)
    (hz : ∀ n, (∫ x, Y n x ∂μ) = 0)
    {F : Ω → ℝ} (hf : MemLp F 2 μ)
    (hp : ∀ n, (∫ x, F x * Y n x ∂μ) = ∫ x, Y n x ^ 2 ∂μ) :
    Summable (fun n => ∫ x, Y n x ^ 2 ∂μ) := by
  apply summable_of_sum_le (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (c := ∫ x, F x ^ 2 ∂μ)
  intro s
  let X := ∑ i ∈ s, Y i
  have he (x : Ω) : X x = ∑ i ∈ s, Y i x := sum_apply _ _ _
  have hm : MemLp X 2 μ := by
    rw [show X = fun x => ∑ i ∈ s, Y i x from funext he]
    exact memLp_finsetSum s fun i _ => ht i
  have h₁ : (∫ x, X x ∂μ) = 0 := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => (ht i).integrable one_le_two)]
    simp [hz]
  have h₂ : (∫ x, X x ^ 2 ∂μ) = ∑ i ∈ s, ∫ x, Y i x ^ 2 ∂μ := by
    have hu : variance X μ = ∑ i ∈ s, variance (Y i) μ :=
      IndepFun.variance_sum (fun i _ => ht i) (fun i _ j _ h => hi.indepFun h)
    rw [variance_eq_sub hm,h₁,zero_pow (by decide : 2 ≠ 0),sub_zero] at hu
    exact hu.trans (sum_congr rfl fun i _ => by rw [variance_eq_sub (ht i),hz,zero_pow (by decide : 2 ≠ 0),sub_zero]; rfl)
  have h₃ : (∫ x, F x * X x ∂μ) = ∑ i ∈ s, ∫ x, Y i x ^ 2 ∂μ := by
    simp only [he,mul_sum]
    rw [integral_finsetSum _ (fun i _ => show Integrable (fun x => F x * Y i x) μ from hf.integrable_mul (ht i))]
    exact sum_congr rfl fun i _ => hp i
  have h : (∫ x, 2*(F x*X x) ∂μ) ≤ ∫ x, F x ^ 2 + X x ^ 2 ∂μ :=
    integral_mono ((hf.integrable_mul hm).const_mul _) (hf.integrable_sq.add hm.integrable_sq)
      (fun x => by nlinarith [sq_nonneg (F x-X x)])
  rw [integral_const_mul,integral_add hf.integrable_sq hm.integrable_sq,h₂,h₃] at h
  linarith

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]

def refresh (j : ℕ) (x : Scales) (u : ℝ) := Function.update x j u

def proj (F : Scales → ℝ) (j : ℕ) (u : ℝ) :=
  ∫ x, F (refresh j x u) ∂Measure.infinitePi q

def component (F : Scales → ℝ) (j : ℕ) (u : ℝ) :=
  proj q F j u - ∫ x, F x ∂Measure.infinitePi q

theorem proj_m {F : Scales → ℝ} (hf : Measurable F) (j : ℕ) :
    Measurable (proj q F j) := by
  have hm : Measurable (fun z : ℝ × Scales => F (refresh j z.2 z.1)) :=
    hf.comp (measurable_update'.comp measurable_swap)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem bounded_int {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable f P :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hb x)

theorem proj_bound {F : Scales → ℝ} {M : ℝ} (hb : ∀ x, |F x| ≤ M)
    (j : ℕ) (u : ℝ) : |proj q F j u| ≤ M := by
  unfold proj
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=Measure.infinitePi q)
    (f:=fun x => F (refresh j x u)) (C:=M) (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hb _)
  
theorem proj_mean {F : Scales → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ x, |F x| ≤ M)
    (j : ℕ) :
    (∫ u, proj q F j u ∂q j) = ∫ x, F x ∂Measure.infinitePi q := by
  have hr := (resample_letter q j).comp Measure.measurePreserving_swap
  have hi := bounded_int ((q j).prod (Measure.infinitePi q)) (hf.comp hr.measurable) (fun _ => hb _)
  have he := integral_map (μ:=(q j).prod (Measure.infinitePi q)) hr.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hr.map_eq] at he
  exact (integral_prod _ hi).symm.trans he.symm

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]


variable {F : Scales → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ x, |F x| ≤ M)

include hf in
theorem component_m (j : ℕ) : Measurable (component q F j) := (proj_m q hf j).sub measurable_const

include hb in
theorem component_bound (j : ℕ) (u : ℝ) : |component q F j u| ≤ M+M := by
  refine (abs_sub _ _).trans (add_le_add (proj_bound q hb j u) ?_)
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=Measure.infinitePi q)
    (f:=F) (C:=M) (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hb _)

include hf hb in
theorem component_zero (j : ℕ) : (∫ u, component q F j u ∂q j) = 0 := by
  unfold component
  rw [integral_sub (bounded_int _ (proj_m q hf j) (proj_bound q hb j)) (integrable_const _),
    proj_mean q hf hb,integral_const,probReal_univ,one_smul,sub_self]

include hf hb in
theorem component_cross (j : ℕ) :
    (∫ x, F x * component q F j (x j) ∂Measure.infinitePi q) =
      ∫ u, (component q F j u)^2 ∂q j := by
  let g := component q F j
  have hg := component_m q hf j
  have hgb := component_bound q hb j
  let G := fun x : Scales => F x * g (x j)
  have hG : Measurable G := hf.mul (hg.comp (measurable_pi_apply _))
  have hG' (x : Scales) : |G x| ≤ M*(M+M) := by
    unfold G
    rw [abs_mul]
    exact mul_le_mul (hb _) (hgb _) (abs_nonneg _) ((abs_nonneg _).trans (hb x))
  have he (u : ℝ) : proj q G j u = (g u)^2 + (∫ x, F x ∂Measure.infinitePi q) * g u := by
    unfold proj G refresh
    simp only [Function.update_self]
    rw [integral_mul_const]
    unfold g component proj refresh
    ring
  change (∫ x, G x ∂_) = _
  rw [← proj_mean q hG hG' j]
  simp_rw [he]
  have hi := bounded_int (q j) hg hgb
  have hm : Integrable (fun u => g u ^ 2) (q j) := by
    apply bounded_int _ (hg.pow_const 2) (M:=(M+M)^2)
    intro u
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb u) _
  rw [integral_add hm (hi.const_mul _),integral_const_mul]
  rw [show (∫ u, g u ∂q j) = 0 from component_zero q hf hb j,mul_zero,add_zero]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]


variable {F : Scales → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ x, |F x| ≤ M)


include hf hb in
theorem component_moment (j : ℕ) : MemLp (component q F j) 2 (q j) :=
  MemLp.of_bound (component_m q hf j).aestronglyMeasurable (M+M)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact component_bound q hb j x)

include hf hb in
theorem component_budget : Summable (fun j => ∫ u, component q F j u ^ 2 ∂q j) := by
  let Y := fun j (x : Scales) => component q F j (x j)
  let P := Measure.infinitePi q
  have hY : iIndepFun Y P := iIndepFun_infinitePi (X:=component q F) (component_m q hf)
  have h (j : ℕ) := measurePreserving_eval_infinitePi q j
  have hm (j : ℕ) : MemLp (Y j) 2 P :=
    (component_moment q hf hb j).comp_measurePreserving (h j)
  have he {f : ℝ → ℝ} (hf' : Measurable f) (j : ℕ) :
      (∫ x, f (x j) ∂P) = ∫ u, f u ∂q j := by
    have ht := integral_map (μ:=P) (h j).measurable.aemeasurable hf'.aestronglyMeasurable
    rw [(h j).map_eq] at ht
    exact ht.symm
  have hz (j : ℕ) : (∫ x, Y j x ∂P) = 0 :=
    (he (component_m q hf j) j).trans (component_zero q hf hb j)
  have hy (j : ℕ) : (∫ x, Y j x ^ 2 ∂P) = ∫ u, component q F j u ^ 2 ∂q j :=
    he ((component_m q hf j).pow_const 2) j
  have hi : MemLp F 2 P := MemLp.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hs := projection_budget hY hm hz hi (fun j => (component_cross q hf hb j).trans (hy j).symm)
  exact hs.congr hy


include hf hb in
theorem slope_avg {D : Scales → ℝ} (hd : Measurable D) {R : ℝ} (hr : ∀ x, |D x| ≤ R)
    (j : ℕ) (hx : ∀ x u v,
      |F (refresh j x v)-F (refresh j x u)-D (refresh j x u)*(log v-log u)| ≤
        2*|log v-log u|^2) (u v : ℝ) :
    |component q F j v - component q F j u - proj q D j u*(log v-log u)| ≤
        2*|log v-log u|^2 := by
  let P := Measure.infinitePi q
  have hu (a : ℝ) : Measurable (fun x : Scales => refresh j x a) :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  have hi (a : ℝ) : Integrable (fun x => F (refresh j x a)) P :=
    bounded_int _ (hf.comp (hu _)) (fun _ => hb _)
  have hD : Integrable (fun x => D (refresh j x u)) P :=
    bounded_int _ (hd.comp (hu _)) (fun _ => hr _)
  have i' : Integrable (fun x => F (refresh j x v)-F (refresh j x u)) (Measure.infinitePi q) :=
    (hi v).sub (hi u)
  unfold component proj
  erw [sub_sub_sub_cancel_right,← integral_sub (hi v) (hi u),← integral_mul_const,
    ← integral_sub i' (hD.mul_const _),← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=P)
    (f:=fun x => F (refresh j x v)-F (refresh j x u)-D (refresh j x u)*(log v-log u))
    (C:=2*|log v-log u|^2) (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hx x u v)

include hf hb in
theorem drift_zero {w : ℕ → ℝ} {K B R : ℝ} (hw : ∀ n, 0 < w n) (hK : 0 ≤ K)
    (hq : ∀ n, dispersed (q n) (w n) K)
    (hB : ∀ n, ∀ᵐ x ∂q n, |log x| ≤ B)
    (hdv : ¬ Summable (fun n => w n ^ 2))
    {D : Scales → ℝ} (hd : Measurable D) (hr : ∀ x, |D x| ≤ R)
    (hx : ∀ᶠ j in atTop, ∀ x u v,
      |F (refresh j x v)-F (refresh j x u)-D (refresh j x u)*(log v-log u)| ≤
        2*|log v-log u|^2) :
    (∫ x, D x ∂Measure.infinitePi q) = 0 := by
  refine slope_vanish q hw hK hq ((abs_nonneg _).trans (hr 0)) hB hdv
    (component q F) (proj q D) (component_m q hf) (proj_m q hd)
    (fun j => (component_moment q hf hb j).integrable_sq) (component_budget q hf hb) ?_
  filter_upwards [hx] with j hj
  exact ⟨proj_mean q hd hr j,proj_bound q hr j,slope_avg q hf hb hd hr j hj⟩

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

open intervalIntegral
def box (f : Scales × ℝ → ℝ) (a b : ℝ) (z : Scales × ℝ) :=
  ∫ t in a..b, f (z.1,t+z.2)

variable {f : Scales × ℝ → ℝ} (hf : Measurable f)

include hf in
theorem box_m (a b : ℝ) : Measurable (box f a b) := by
  have hm : Measurable (fun z : (Scales × ℝ) × ℝ => f (z.1.1,z.2+z.1.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.add (measurable_snd.comp measurable_fst)))
  have hi (s : Set ℝ) : Measurable (fun z : Scales × ℝ => ∫ t in s, f (z.1,t+z.2)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact (hi _).sub (hi _)

theorem box_bound {M : ℝ} (hb : ∀ z, |f z| ≤ M) (a b : ℝ) (z : Scales × ℝ) :
    |box f a b z| ≤ M * |b-a| := by
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => by
    rw [Real.norm_eq_abs];exact hb _)

include hf in
theorem slice_int {M : ℝ} (hb : ∀ z, |f z| ≤ M) (x : Scales) (a b : ℝ) :
    IntervalIntegrable (fun t => f (x,t)) volume a b := by
  rw [intervalIntegrable_iff]
  apply (intervalIntegrable_iff.mp (intervalIntegrable_const (c:=M))).mono'
    (hf.comp measurable_prodMk_left).aestronglyMeasurable
  exact ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hb _

include hf in
theorem box_diff {M : ℝ} (hb : ∀ z, |f z| ≤ M) (x : Scales) (a b s : ℝ) :
    box f a b (x,s) - box f a b (x,0) =
    (∫ t in b..b+s, f (x,t)) - ∫ t in a..a+s, f (x,t) := by
  unfold box
  simp only [add_zero]
  rw [integral_comp_add_right (fun t => f (x,t))]
  have h := integral_interval_sub_interval_comm (slice_int hf hb x a b)
    (slice_int hf hb x (a+s) (b+s)) (slice_int hf hb x a (a+s))
  linarith

include hf in
theorem box_lip (hb : ∀ z, |f z| ≤ 1/2) (a b : ℝ) (x : Scales) (u v : ℝ) :
    |box f a b (x,u)-box f a b (x,v)| ≤ |u-v| := by
  unfold box
  dsimp only
  rw [integral_comp_add_right (fun t => f (x,t)),integral_comp_add_right (fun t => f (x,t)),
    integral_interval_sub_interval_comm (slice_int hf hb x _ _) (slice_int hf hb x _ _) (slice_int hf hb x _ _)]
  have h (y : ℝ) : |∫ t in y+u..y+v, f (x,t)| ≤ 1/2 * |u-v| := by
    rw [← Real.norm_eq_abs,abs_sub_comm u v]
    simpa only [add_sub_add_left_eq_sub] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=y+u) (b:=y+v) (f:=fun t => f (x,t)) (C:=1/2) (fun _ _ => by
        rw [Real.norm_eq_abs];exact hb _)
  exact (abs_sub _ _).trans (by linarith [h a,h b])

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

open intervalIntegral

def stepLog (n : ℕ) (u : ℝ) := if n = 0 then 0 else log u

def additiveEvent (f : Scales × ℝ → ℝ) :=
  ∀ (n : ℕ) x u v t, f (refresh n x v,t) = f (refresh n x u,t+(stepLog n v-stepLog n u))

theorem box_additive {f : Scales × ℝ → ℝ} (h : additiveEvent f) (a b : ℝ) :
    additiveEvent (box f a b) := by
  intro n x u v t
  unfold box
  simp only [h n x u v,add_assoc]

theorem box_error {g : Scales × ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ z, |g z| ≤ M) (hl : ∀ x u v, |g (x,u)-g (x,v)| ≤ |u-v|)
    (x : Scales) (a s : ℝ) :
    |(∫ t in a..a+s, g (x,t)) - g (x,a)*s| ≤ |s|^2 := by
  have h : (∫ t in a..a+s, g (x,a)) = g (x,a)*s := by
    rw [intervalIntegral.integral_const,smul_eq_mul];ring
  rw [← h,← intervalIntegral.integral_sub (slice_int hg hb x a _) intervalIntegrable_const,
    ← Real.norm_eq_abs]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=a+s) (f:=fun t => g (x,t)-g (x,a)) (C:=|s|) (by
      intro t ht
      rw [Real.norm_eq_abs]
      exact (hl x t a).trans (by simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc ht)))
  simpa [sq] using he

theorem box_taylor {g : Scales × ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ z, |g z| ≤ M) (hl : ∀ x u v, |g (x,u)-g (x,v)| ≤ |u-v|)
    (ha : additiveEvent g) (a b : ℝ) (j : ℕ) (hj : 0 < j) (x : Scales) (u v : ℝ) :
    |box g a b (refresh j x v,0) - box g a b (refresh j x u,0) -
      (g (refresh j x u,b)-g (refresh j x u,a))*(log v-log u)| ≤ 2*|log v-log u|^2 := by
  rw [box_additive ha a b j x u v,zero_add,box_diff hg hb]
  simp only [stepLog,ite_eq_right hj.ne']
  let y := refresh j x u
  let s := log v-log u
  have hh := (abs_sub _ _).trans
    (add_le_add (box_error hg hb hl y b s) (box_error hg hb hl y a s))
  rw [← two_mul] at hh
  apply le_trans _ hh
  apply le_of_eq
  congr 1
  unfold y s
  ring

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]

structure Spread where
  w : ℕ → ℝ
  K : ℝ
  B : ℝ
  hw : ∀ n, 0 < w n
  hK : 0 ≤ K
  hq : ∀ n, dispersed (q n) (w n) K
  hB : ∀ n, ∀ᵐ x ∂q n, |log x| ≤ B
  hdv : ¬ Summable (fun n => w n ^ 2)

def early (C : Set Scales) :=
  ∀ᶠ j in atTop, ∀ (x : Scales) u v, refresh j x u ∈ C ↔ refresh j x v ∈ C

variable (d : Spread q)
    {g : Scales × ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ z, |g z| ≤ M) (hl : ∀ x u v, |g (x,u)-g (x,v)| ≤ |u-v|)
    (ha : additiveEvent g)

include d hg hb hl ha in
theorem equal_early {C : Set Scales} (hm : MeasurableSet C) (he : early C) (a b : ℝ) :
    (∫ x in C, g (x,b) ∂Measure.infinitePi q) =
      ∫ x in C, g (x,a) ∂Measure.infinitePi q := by
  let F := C.indicator (fun x => box g a b (x,0))
  let D := C.indicator (fun x => g (x,b)-g (x,a))
  have hmF : Measurable F := ((box_m hg a b).comp measurable_prodMk_right).indicator hm
  have hmD : Measurable D := ((hg.comp measurable_prodMk_right).sub
    (hg.comp measurable_prodMk_right)).indicator hm
  have hM := (abs_nonneg _).trans (hb (0,0))
  have hF (x : Scales) : |F x| ≤ M*|b-a| := by
    unfold F
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx];exact box_bound hb a b _
    rw [Set.indicator_of_notMem hx,abs_zero];positivity
  have hD (x : Scales) : |D x| ≤ M+M := by
    unfold D
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx];exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    rw [Set.indicator_of_notMem hx,abs_zero];positivity
  have hz : (∫ x, D x ∂Measure.infinitePi q) = 0 := by
    refine drift_zero q hmF hF d.hw d.hK d.hq d.hB d.hdv hmD hD ?_
    filter_upwards [he,eventually_gt_atTop 0] with j hj hj' x u v
    unfold F D
    by_cases hu : refresh j x u ∈ C
    · rw [Set.indicator_of_mem ((hj x u v).mp hu),Set.indicator_of_mem hu,Set.indicator_of_mem hu]
      exact box_taylor hg hb hl ha a b j hj' x u v
    have hv := mt (hj x u v).mpr hu
    simp only [Set.indicator_of_notMem hu,Set.indicator_of_notMem hv,sub_zero,zero_mul,abs_zero]
    positivity
  have hi (s : ℝ) : Integrable (fun x => g (x,s)) (Measure.infinitePi q) :=
    bounded_int _ (hg.comp measurable_prodMk_right) fun _ => hb _
  unfold D at hz
  rw [integral_indicator hm,integral_sub (hi b).integrableOn (hi a).integrableOn] at hz
  exact sub_eq_zero.mp hz

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]

variable (d : Spread q)
    {g : Scales × ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ z, |g z| ≤ M) (hl : ∀ x u v, |g (x,u)-g (x,v)| ≤ |u-v|)
    (ha : additiveEvent g)


theorem early_cylinder {C : Set Scales} (hc : C ∈ measurableCylinders (fun _ : ℕ => ℝ)) :
    early C := by
  obtain ⟨J,S,_,heq⟩ := (mem_measurableCylinders C).mp hc
  filter_upwards [eventually_gt_atTop (J.sup id)] with j hj x u v
  have h' : J.restrict (refresh j x u) = J.restrict (refresh j x v) := by
    funext i
    have hh : i.val < j := lt_of_le_of_lt (le_sup (f:=id) i.property) hj
    change Function.update x j u i.val = Function.update x j v i.val
    rw [Function.update_of_ne hh.ne,Function.update_of_ne hh.ne]
  rw [heq,mem_cylinder,mem_cylinder,h']

include d hg hb hl ha in
theorem equal_sections (a b : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi q, g (x,b) = g (x,a) := by
  let P := Measure.infinitePi q
  have hi (s : ℝ) : Integrable (fun x => g (x,s)) P :=
    bounded_int _ (hg.comp measurable_prodMk_right) fun _ => hb _
  have hu : (∫ x, g (x,b) ∂P) = ∫ x, g (x,a) ∂P := by
    simpa [P] using equal_early q d hg hb hl ha MeasurableSet.univ
      (show early Set.univ from Eventually.of_forall fun _ _ _ _ => Iff.rfl) a b
  have h : ∀ C : Set Scales, MeasurableSet C →
      (∫ x in C, g (x,b) ∂P) = ∫ x in C, g (x,a) ∂P := by
    refine MeasurableSpace.induction_on_inter
      (C:=fun C _ => (∫ x in C, g (x,b) ∂P) = ∫ x in C, g (x,a) ∂P)
      (s:=measurableCylinders (fun _ : ℕ => ℝ)) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (by simp) (fun C hC => ?_) (fun C hC h => ?_)
      (fun u hd hm h => ?_)
    · exact equal_early q d hg hb hl ha (MeasurableSet.of_mem_measurableCylinders hC)
        (early_cylinder hC) a b
    · rw [setIntegral_compl hC (hi b),setIntegral_compl hC (hi a),h,hu]
    rw [integral_iUnion hm hd (hi b).integrableOn,integral_iUnion hm hd (hi a).integrableOn]
    exact tsum_congr h
  exact (hi b).ae_eq_of_forall_setIntegral_eq _ _ (hi a) (fun C hc _ => h C hc)

include d hg hb hl ha in
theorem equal_all : ∀ᵐ x ∂Measure.infinitePi q, ∀ t, g (x,t) = g (x,0) := by
  filter_upwards [ae_all_iff.mpr (fun t : ℚ => equal_sections q d hg hb hl ha 0 t)] with x hx
  have hc : Continuous (fun t => g (x,t)) :=
    (LipschitzWith.of_dist_le_mul (K:=1) (fun a b => by
      simpa [Real.dist_eq] using hl x a b)).continuous
  exact fun t => congrFun (Continuous.ext_on Rat.denseRange_cast hc continuous_const
    (by rintro _ ⟨r,rfl⟩;exact hx r)) t

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]

variable (d : Spread q)
    {f : Scales × ℝ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1/2)
    (ha : additiveEvent f)

include hf hb in
theorem box_derivative (x : Scales) :
    ∀ᵐ t : ℝ ∂volume, HasDerivAt (fun r => box f 0 r (x,t)) (f (x,t)) 0 := by
  have h : LocallyIntegrable (fun t => f (x,t)) volume := by
    intro t
    refine ⟨Set.Ioc (t-1) (t+1),Ioc_mem_nhds (by linarith) (by linarith),?_⟩
    exact (slice_int hf hb x _ _).1
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral h] with t ht
  have e : (fun r => box f 0 r (x,t)) = fun r => ∫ s in t..t+r, f (x,s) := by
    ext r
    unfold box
    dsimp only
    rw [intervalIntegral.integral_comp_add_right (fun s => f (x,s)),zero_add,add_comm r t]
  rw [e]
  have ht' : HasDerivAt (fun u => ∫ s in t..u, f (x,s)) (f (x,t)) (t+0) := by
    rw [add_zero]
    exact ht t
  exact ht'.comp_const_add t 0

include hf hb in
theorem box_continuous (x : Scales) (t : ℝ) : Continuous (fun r => box f 0 r (x,t)) := by
  have h := intervalIntegral.continuous_primitive (slice_int hf hb x) t
  unfold box
  simp only [intervalIntegral.integral_comp_add_right (fun s => f (x,s)),zero_add]
  exact h.comp (continuous_id.add continuous_const)

include d hf hb ha in
theorem every_length :
    ∀ᵐ x ∂Measure.infinitePi q, ∀ t r, box f 0 r (x,t) = box f 0 r (x,0) := by
  have h (r : ℚ) := equal_all q d (box_m hf 0 (r:ℝ)) (box_bound hb 0 _) (box_lip hf hb 0 _)
    (box_additive ha 0 _)
  filter_upwards [ae_all_iff.mpr h] with x hx t r
  exact congrFun (Continuous.ext_on Rat.denseRange_cast (box_continuous hf hb x t)
    (box_continuous hf hb x 0) (by rintro _ ⟨s,rfl⟩;exact hx s t)) r

include d hf hb ha in
theorem vertical_constant :
    ∀ᵐ x ∂Measure.infinitePi q, ∀ᵐ t : ℝ ∂volume, f (x,t) = box f 0 1 (x,0) := by
  filter_upwards [every_length q d hf hb ha] with x hx
  have hd := box_derivative hf hb x
  obtain ⟨s,hs⟩ := hd.exists
  have hh (u : ℝ) : (fun r => box f 0 r (x,u)) = (fun r => box f 0 r (x,0)) :=
    funext (hx u)
  rw [hh] at hs
  have he : ∀ᵐ t : ℝ ∂volume, f (x,t) = f (x,s) := by
    filter_upwards [hd] with t ht
    rw [hh] at ht
    exact ht.unique hs
  have hb' : box f 0 1 (x,0) = f (x,s) := by
    unfold box
    simp only [add_zero]
    rw [intervalIntegral.integral_of_le zero_le_one]
    rw [setIntegral_congr_ae measurableSet_Ioc (g:=fun _ => f (x,s)) (he.mono fun _ h _ => h)]
    simp [Real.volume_real_Ioc]
  rwa [hb']

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]

variable (d : Spread q)
    {f : Scales × ℝ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1/2)
    (ha : additiveEvent f)


theorem orbit_clean {g : Scales × ℝ → ℝ} (h : additiveEvent g) (x : Scales)
    (n : ℕ) (t : ℝ) : ∃ s, g (clean n x,t) = g (x,s) := by
  have step (y : Scales) (j : ℕ) (a : ℝ) :
      ∃ b, g (Function.update y j 1,a) = g (y,b) := by
    refine ⟨a+(stepLog j 1-stepLog j (y j)),?_⟩
    simpa only [refresh,Function.update_eq_self] using h j y (y j) 1 a
  induction n generalizing t with
  | zero =>
    have he : clean 0 x = Function.update x 0 1 := by
      ext i
      by_cases hi : i = 0 <;> simp [clean,hi]
    rw [he]
    exact step x 0 t
  | succ n ih =>
    have he : clean (n+1) x = Function.update (clean n x) (n+1) 1 := by
      ext i
      by_cases hi : i = n+1
      · simp [clean,hi]
      simp [clean,hi,show i ≤ n+1 ↔ i ≤ n by omega]
    rw [he]
    obtain ⟨a,h₁⟩ := step (clean n x) (n+1) t
    obtain ⟨b,h₂⟩ := ih a
    exact ⟨b,h₁.trans h₂⟩

include d hf hb ha in
theorem mean_tail :
    InCompletedTail (Measure.infinitePi q) {x | 0 < box f 0 1 (x,0)} := by
  intro n
  let k := fun y : Scales => clean n (fun i => y (i-n))
  have hk : Measurable k := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ≤ n
    · simp only [k,clean,ite_eq_left hi];exact measurable_const
    simp only [k,clean,ite_eq_right hi];exact measurable_pi_apply _
  refine ⟨{x | 0 < box f 0 1 (k x,0)},measurableSet_lt measurable_const
    ((box_m hf 0 1).comp (hk.prodMk measurable_const)),?_⟩
  filter_upwards [every_length q d hf hb ha] with x hx
  have he : k (dropLetters n x) = clean n x := by
    ext i
    by_cases hi : i ≤ n
    · simp [k,clean,hi]
    simp [k,clean,hi,dropLetters,Nat.add_sub_of_le (le_of_not_ge hi)]
  obtain ⟨s,hs⟩ := orbit_clean (box_additive ha 0 1) x n 0
  change (0 < box f 0 1 (x,0)) = (0 < box f 0 1 (k (dropLetters n x),0))
  rw [he,hs,hx s]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable (q : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (q j)]

variable (d : Spread q)
    {f : Scales × ℝ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1/2)
    (ha : additiveEvent f)



variable {m : Measure ℝ} (l : BandLaw m)

include d hf hb ha l in
theorem fixed_start (hq : q 1 ≪ m) (w : ℝ) :
    ∀ᵐ x ∂Measure.infinitePi q, 0 < f (x,w) ↔
      0 < Measure.infinitePi q {y | 0 < box f 0 1 (y,0)} := by
  let P := Measure.infinitePi q
  let b := P {y | 0 < box f 0 1 (y,0)}
  have hg := resample_letter q 1
  have ht : MeasurableSet {x | 0 < f (x,w) ↔ 0 < b} := by
    by_cases h : 0 < b
    · simp only [h,iff_true]
      exact measurableSet_lt measurable_const (hf.comp measurable_prodMk_right)
    simp only [h,iff_false]
    exact (measurableSet_lt measurable_const (hf.comp measurable_prodMk_right)).compl
  change ∀ᵐ x ∂P, 0 < f (x,w) ↔ 0 < b
  rw [← show (P.prod (q 1)).map (fun z => Function.update z.1 1 z.2) = P from hg.map_eq,
    ae_map_iff hg.measurable.aemeasurable ht]
  apply (Measure.ae_prod_iff_ae_ae (ht.preimage hg.measurable)).mpr
  filter_upwards [vertical_constant q d hf hb ha,certain q (mean_tail q d hf hb ha)]
    with x hx hy
  let S := {t : ℝ | f (x,t) ≠ box f 0 1 (x,0)}
  have hs : MeasurableSet S := (measurableSet_eq_fun (hf.comp measurable_prodMk_left) measurable_const).compl
  have hz : volume S = 0 := ae_iff.mp hx
  filter_upwards [hq.ae_le (shifted_log_avoids l hs hz (w-log (x 1)))] with u hu
  have h : f (x,log u+(w-log (x 1))) = box f 0 1 (x,0) := not_not.mp hu
  have he := ha 1 x (x 1) u w
  simp only [refresh,Function.update_eq_self,stepLog,one_ne_zero,ite_false] at he
  change 0 < f (Function.update x 1 u,w) ↔ 0 < b
  rw [he,show w+(log u-log (x 1)) = log u+(w-log (x 1)) by ring,h]
  exact hy

include d l in
theorem additive_zero_one (hq : q 1 ≪ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {U : Set (Scales × ℝ)} (hm : MeasurableSet U)
    (hu : ∀ (n : ℕ) x u v t, (refresh n x v,t) ∈ U ↔ (refresh n x u,t+(stepLog n v-stepLog n u)) ∈ U) :
    ∃ b : Prop, ∀ᵐ z ∂(Measure.infinitePi q).prod μ, z ∈ U ↔ b := by
  let g := U.indicator (fun _ => (1:ℝ)/2)
  have hg : Measurable g := measurable_const.indicator hm
  have hg' (z) : |g z| ≤ 1/2 := by
    by_cases h : z ∈ U <;> simp [g,h]
  have hga : additiveEvent g := by
    intro n x u v t
    simp only [g,Set.indicator,hu n x u v]
  let b := 0 < Measure.infinitePi q {y | 0 < box g 0 1 (y,0)}
  have he : ∀ᵐ z ∂μ.prod (Measure.infinitePi q), (z.2,z.1) ∈ U ↔ b := by
    have hs : MeasurableSet {z : ℝ × Scales | (z.2,z.1) ∈ U ↔ b} := by
      by_cases h : b
      · simp only [h,iff_true]; exact measurable_swap hm
      simp only [h,iff_false]; exact (measurable_swap hm).compl
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards with w
    filter_upwards [fixed_start q d hg hg' hga l hq w] with x hx
    refine Iff.trans ?_ hx
    by_cases h : (x,w) ∈ U <;> simp [g,h]
  exact ⟨b,Measure.measurePreserving_swap.quasiMeasurePreserving.ae he⟩

end Irregular.Recovery
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer


def canon (z : Scales × ℝ) : Scales × ℝ := (fun i => exp (log (z.1 i)),z.2)

theorem canon_m : Measurable canon :=
  (Measurable.of_eval (fun i => measurable_exp.comp
    (measurable_log.comp ((measurable_pi_apply i).comp measurable_fst)))).prodMk measurable_snd

theorem canon_phase (x : Scales) (t : ℝ) (k : ℕ) :
    productPhase (canon (x,t)).1 t k = exp (t+total x k) := by
  rw [exp_add]
  unfold total productPhase
  rw [exp_sum]
  rfl

theorem phase_change (n : ℕ) (x : Scales) (u v t : ℝ) {k : ℕ} (h : n ≤ k) :
    productPhase (canon (refresh n x v,t)).1 t k =
    productPhase (canon (refresh n x u,t)).1 (t+(stepLog n v-stepLog n u)) k := by
  change productPhase (canon (refresh n x v,t)).1 t k =
    productPhase (canon (refresh n x u,t+(stepLog n v-stepLog n u))).1 _ k
  rw [canon_phase,canon_phase]
  congr 1
  by_cases hn : n = 0
  · subst n
    simp only [stepLog,ite_true,sub_self,add_zero]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hne : i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hi).1
    simp [refresh,hne]
  have hn' : n ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,h⟩
  have he (a : ℝ) : total (refresh n x a) k = (∑ i ∈ (Icc 1 k).erase n, log (x i)) + log a := by
    unfold total
    rw [← sum_erase_add _ _ hn']
    congr 1
    · exact sum_congr rfl fun i hi => by simp [refresh,(mem_erase.mp hi).1]
    simp [refresh]
  rw [he,he]
  simp only [stepLog,ite_eq_right hn]
  ring

end Irregular.Recovery
end
end

section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (hq : ∀ j ∈ O, q j = b.ref)

theorem drift_model (P : Measure (Scales × ℝ)) [IsProbabilityMeasure P]
    (hg : ∀ᵐ z ∂P, canon z = z)
    {U : Set (Letters A)} (ht : InCompletedTail ((P ⊗ₘ cOut b O hq).map Prod.snd) U) :
    ∃ F : Set (Scales × ℝ), MeasurableSet F ∧
      (∀ (n : ℕ) x u v t, (refresh n x v,t) ∈ F ↔
        (refresh n x u,t+(stepLog n v-stepLog n u)) ∈ F) ∧
      ∀ᵐ z ∂P ⊗ₘ cOut b O hq, z.1 ∈ F ↔ z.2 ∈ U := by
  let H := cOut b O hq
  choose D hd he using ht
  let T := fun n => dropLetters n ⁻¹' D n
  have hd' (n : ℕ) : Measurable (dropLetters (A:=A) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (n+i)
  let V := fun n => {z : Scales × ℝ | 0 < H (canon z) (T n)}
  have hv (n : ℕ) : MeasurableSet (V n) :=
    measurableSet_lt measurable_const
      ((Kernel.measurable_coe H ((hd n).preimage (hd' n))).comp canon_m)
  let F := limsup V atTop
  have hF : MeasurableSet F := MeasurableSet.measurableSet_limsup hv
  refine ⟨F,hF,?_,?_⟩
  · intro n x u v t
    let r := t+(stepLog n v-stepLog n u)
    let a := canon (refresh n x v,t)
    let a' := canon (refresh n x u,r)
    unfold F
    rw [mem_limsup_iff_frequently_mem,mem_limsup_iff_frequently_mem]
    apply frequently_congr
    filter_upwards [eventually_ge_atTop n] with k hk
    have h : ∀ j ≥ k, b.law O q a j = b.law O q a' j := by
      intro j hj
      unfold Rows.law
      have e : productPhase a.1 a.2 j = productPhase a'.1 a'.2 j :=
        phase_change n x u v t (hk.trans hj)
      rw [e]
    have h' := congrArg (fun μ : Measure (Letters A) => μ (D k)) (suffix_same _ _ k h)
    simp only [Measure.map_apply (hd' k) (hd k)] at h'
    have he : H a (T k) = H a' (T k) := h'
    change 0 < H a (T k) ↔ 0 < H a' (T k)
    rw [he]
  have htail : ∀ᵐ z ∂P, ∀ n, U =ᵐ[H z] T n := by
    apply ae_all_iff.mpr
    intro n
    exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_snd.aemeasurable (he n))
  have ht' : MeasurableSet {z : Physical A | z.1 ∈ F ↔ z.2 ∈ T 0} := by
    have ha : MeasurableSet ((fun z : Physical A => z.1) ⁻¹' F) := hF.preimage measurable_fst
    have hb : MeasurableSet ((Prod.snd : Physical A → _) ⁻¹' T 0) := ((hd 0).preimage (hd' 0)).preimage measurable_snd
    convert (ha.inter hb).union (ha.compl.inter hb.compl) using 1
    ext z
    simp [Set.mem_preimage,T]
    tauto
  have hu : ∀ᵐ z ∂P ⊗ₘ H, z.1 ∈ F ↔ z.2 ∈ T 0 := by
    apply Measure.ae_compProd_of_ae_ae ht'
    filter_upwards [hg,htail] with z hz hz''
    have hu : InCompletedTail (Measure.infinitePi (b.law O q z)) U :=
      fun n => ⟨D n,hd n,hz'' n⟩
    have heq (n : ℕ) : H (canon z) (T n) = H z U := by
      rw [hz]
      exact measure_congr (hz'' n).symm
    filter_upwards [certain _ hu,hz'' 0] with y hy hy'
    change (z ∈ limsup V atTop ↔ y ∈ T 0)
    rw [mem_limsup_iff_frequently_mem,← hy',hy]
    simp only [V,Set.mem_ofPred_eq,heq,frequently_const]
    rfl
  filter_upwards [hu,ae_of_ae_map measurable_snd.aemeasurable (he 0)] with z hz hz'
  exact hz.trans (iff_of_eq hz'.symm)


theorem drift_fiber {m : Measure ℝ} (l : BandLaw m)
    (p : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (p j)]
    (d : Spread p) (hp : ∀ j, p j ≪ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {U : Set (Letters A)}
    (ht : InCompletedTail (((Measure.infinitePi p).prod μ ⊗ₘ cOut b O hq).map Prod.snd) U) :
    let Q := ((Measure.infinitePi p).prod μ ⊗ₘ cOut b O hq).map Prod.snd
    Q U = 0 ∨ Q Uᶜ = 0 := by
  let P := (Measure.infinitePi p).prod μ
  let H := cOut b O hq
  have hg : ∀ᵐ z ∂P, canon z = z := by
    have h (i : ℕ) := (measurePreserving_eval_infinitePi p i).quasiMeasurePreserving.ae
      ((hp i).ae_le l.positive)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_all_iff.mpr h)] with z hz
    exact Prod.ext (funext fun i => exp_log (hz i).1) rfl
  obtain ⟨F,hm,hh,he⟩ := drift_model b O hq P hg ht
  obtain ⟨c,hc⟩ := additive_zero_one p d l (hp 1) μ hm hh
  have hfst : MeasurePreserving Prod.fst (P ⊗ₘ H) P :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  obtain ⟨D,hD,heq⟩ := ht 0
  let T := dropLetters 0 ⁻¹' D
  have hT : MeasurableSet T := hD.preimage (Measurable.of_eval fun i => measurable_pi_apply (0+i))
  have hs : ∀ᵐ y ∂(P ⊗ₘ H).map Prod.snd, y ∈ T ↔ c := by
    rw [ae_map_iff measurable_snd.aemeasurable (show MeasurableSet {y | y ∈ T ↔ c} by
      by_cases h : c
      · simp only [h,iff_true];exact hT
      simp only [h,iff_false];exact hT.compl)]
    filter_upwards [he,hfst.quasiMeasurePreserving.ae hc,
      ae_of_ae_map measurable_snd.aemeasurable heq] with z hz hz' hz''
    exact (iff_of_eq hz''.symm).trans (hz.symm.trans hz')
  by_cases h : c
  · right
    exact ae_iff.mp (show ∀ᵐ y ∂(P ⊗ₘ H).map Prod.snd, y ∈ U from
      (hs.and heq).mono fun _ hy => hy.2.mpr (hy.1.mpr h))
  left
  have hn : ∀ᵐ y ∂(P ⊗ₘ H).map Prod.snd, y ∉ U :=
    (hs.and heq).mono fun _ hy hu => h (hy.1.mp (hy.2.mp hu))
  simp only [ae_iff,not_not] at hn
  exact hn

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {κ : Type*} [MeasurableSpace κ] {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ)


omit [IsProbabilityMeasure m] in
theorem log_small (l : BandLaw m) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    m.real {x | |log x-t| ≤ r} ≤ 2*l.d*l.M*r := by
  have hm : MeasurableSet {x | |log x-t| ≤ r} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_log.sub measurable_const)) measurable_const
  rw [l.weight hm,← log_bin_mass l.ha l.hs hm]
  have h : exp ⁻¹' {x | |log x-t| ≤ r} = Set.Icc (t-r) (t+r) := by
    ext u
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,log_exp,Set.mem_Icc,abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [h]
  have hb := logDensity_bounds l.ha l.had l.hb l.hs
  have he := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Set.Icc (t-r) (t+r)) (f:=logDensity l.ρ) (C:=l.d*l.M) measure_Icc_lt_top
    (fun x _ => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1];exact (hb x).2)
  rw [Real.norm_eq_abs,Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ t+r-(t-r))] at he
  exact (le_abs_self _).trans (he.trans (by linarith))

def cellSize (j : ℕ) (i : κ) := (m.map (p j).g).real {i}

theorem spread_cell [StandardBorelSpace κ] (l : BandLaw m) (j : ℕ) (w : ℕ → κ)
    (hw : 0 < cellSize p j (w j)) :
    dispersed (cellLaw p j w) (cellSize p j (w j)) (2*l.d*l.M) := by
  intro t δ hδ
  let E := {x : ℝ | |log x-t| ≤ δ*cellSize p j (w j)}
  have he : MeasurableSet E :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_log.sub measurable_const)) measurable_const
  have hg : Measurable (p j).g := bin_m (p j) id
  have hn : m.map (p j).g {w j} ≠ 0 := by
    intro hz
    simp [cellSize,measureReal_def,hz] at hw
  change (condDistrib id (p j).g m (w j)).real E ≤ _
  rw [measureReal_def,condDistrib_apply_of_ne_zero hg measurable_id _ hn E,
    Measure.map_apply (hg.prodMk measurable_id) ((measurableSet_singleton _).prod he),
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  let S := (fun x => ((p j).g x,id x)) ⁻¹' ({w j} ×ˢ E)
  change (cellSize p j (w j))⁻¹ * m.real S ≤ _
  rw [inv_mul_le_iff₀ hw]
  refine (measureReal_mono (show S ⊆ E from fun _ hx => hx.2) (measure_ne_top _ _)).trans ?_
  exact (log_small l t (mul_pos hδ hw).le).trans (by linarith)


theorem cell_mean [StandardBorelSpace κ] (j : ℕ) (s : Finset κ)
    (hs : ∀ᵐ x ∂m, (p j).g x ∈ s)
    {w : ℝ} (hw : 0 < w) (hc : s.card*w ≤ 1) :
    w^2 ≤ 8 * ∫ x, cellSize p j ((p j).g x) ^ 2 ∂m := by
  let g := (p j).g
  have hg : Measurable g := bin_m (p j) id
  have hm (i : κ) (_ : i ∈ s) : MeasurableSet {x | g x = i} := hg (measurableSet_singleton _)
  let z := fun i => m.real {x | g x = i}
  have he (i) : cellSize p j i = z i := by
    change (m.map g).real {i} = _
    rw [measureReal_def,Measure.map_apply hg (measurableSet_singleton _)]
    rfl
  have hz : ∑ i ∈ s, z i = 1 := by
    simpa [z] using (finite_readout m s g hs hm (fun _ => 1)).symm
  have hx (i : κ) : w^2 * z i ≤ w^3/2 + 4*(z i*z i ^ 2) := by
    have h : 0 ≤ z i := measureReal_nonneg
    rcases le_total (z i) (w/2) with h'|h'
    · have ha := mul_le_mul_of_nonneg_left h' (sq_nonneg w)
      linarith [mul_nonneg h (sq_nonneg (z i))]
    have ha : w^2 ≤ 4*z i ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ha h,pow_nonneg hw.le 3]
  have h := sum_le_sum (s:=s) (fun i _ => hx i)
  rw [← mul_sum,hz,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  rw [finite_readout m s g hs hm (fun i => cellSize p j i ^ 2)]
  simp_rw [he]
  change w^2 ≤ 8 * ∑ i ∈ s, z i * z i^2
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg w)]

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

set_option maxHeartbeats 800000 in
theorem divergence_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (Y j)) (hi : iIndepFun Y μ)
    (hb : ∀ j x, Y j x ∈ Set.Icc (0:ℝ) 1)
    (hd : ¬ Summable (fun j => ∫ x, Y j x ∂μ)) :
    ∀ᵐ x ∂μ, ¬ Summable (fun j => Y j x) := by
  have ht (j) : MemLp (Y j) 2 μ := MemLp.of_bound (hm j).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb j x).1];exact (hb j x).2)
  have hv (j) : variance (Y j) μ ≤ ∫ x, Y j x ∂μ := by
    rw [variance_eq_sub (ht j)]
    refine le_trans (sub_le_self _ (sq_nonneg _))
      (integral_mono (ht j).integrable_sq ((ht j).integrable one_le_two) ?_)
    exact fun x => by simpa only [sq,mul_one,Pi.mul_apply] using
      mul_le_mul_of_nonneg_left (hb j x).2 (hb j x).1
  have h (n : ℕ) : ∀ᵐ x ∂μ, ¬∀ s : Finset ℕ, ∑ j ∈ s, Y j x ≤ (n:ℝ) := by
    let E := {x | ∀ s : Finset ℕ, ∑ j ∈ s, Y j x ≤ (n:ℝ)}
    suffices h : μ.real E = 0 by
      rw [measureReal_def,ENNReal.toReal_eq_zero_iff] at h
      simp only [ae_iff,not_not]
      exact h.resolve_right (measure_ne_top _ _)
    by_contra hn
    have hp : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    have hbig : ¬ ∀ s : Finset ℕ, ∑ j ∈ s, (∫ x, Y j x ∂μ) ≤ 2*n + 4/μ.real E := by
      intro hh
      exact hd (summable_of_sum_le (fun j => integral_nonneg (fun x => (hb j x).1)) hh)
    obtain ⟨s,hs⟩ := not_forall.mp hbig
    let X := ∑ j ∈ s, Y j
    have he (x : Ω) : X x = ∑ j ∈ s, Y j x := sum_apply _ _ _
    have hx : MemLp X 2 μ := by
      rw [show X = fun x => ∑ j ∈ s, Y j x from funext he]
      exact memLp_finsetSum s fun i _ => ht i
    let a := ∫ x, X x ∂μ
    have ha : a = ∑ j ∈ s, ∫ x, Y j x ∂μ := by
      unfold a
      simp_rw [he]
      exact integral_finsetSum _ (fun j _ => (ht j).integrable one_le_two)
    have ha' : 2*n + 4/μ.real E < a := ha.symm ▸ lt_of_not_ge hs
    have hn' : 0 < 4/μ.real E := by positivity
    have hpos : 0 < a := by linarith
    have hh : variance X μ ≤ a := by
      rw [ha]
      exact (IndepFun.variance_sum (fun i _ => ht i) (fun i _ j _ h => hi.indepFun h)).trans_le
        (sum_le_sum fun j _ => hv j)
    have hu : E ⊆ {x | a/2 ≤ |X x-a|} := by
      intro x h
      have h' : X x ≤ n := (he x).trans_le (h s)
      change a/2 ≤ |X x-a|
      linarith [neg_le_abs (X x-a)]
    have hv' := (measure_mono hu).trans (meas_ge_le_variance_div_sq hx
      (show 0 < a/2 by linarith))
    have hx' : μ.real E ≤ variance X μ / (a/2)^2 := by
      rw [measureReal_def]
      simpa only [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg (a/2)))] using
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hv'
    have hv'' := (le_div_iff₀ (by positivity : 0 < (a/2)^2)).mp hx'
    have he' : 4 < a*μ.real E := (div_lt_iff₀ hp).mp (by linarith)
    linarith [mul_lt_mul_of_pos_right he' hpos]
  filter_upwards [ae_all_iff.mpr h] with x hx hs
  obtain ⟨n,hn⟩ := exists_nat_gt (∑' j, Y j x)
  exact hx n fun s => (hs.sum_le_tsum s (fun i _ => (hb i x).1)).trans hn.le

end Irregular.Recovery
end
end
section
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular.Recovery
open scoped Classical Topology
open SequenceLaw FilterChain RowModel Rows Observer

variable {κ : Type*} [MeasurableSpace κ] [StandardBorelSpace κ] {m : Measure ℝ} [IsProbabilityMeasure m]
    (p : ℕ → Binning m κ)


def countCap (r : Resets) (C : ℝ) :=
  ∀ k, ∃ s : Finset κ, (∀ᵐ x ∂m, (p (r.s k)).g x ∈ s) ∧
    s.card ≤ C * exp (r.g (r.s k))

theorem positive_cells (j : ℕ) :
    ∀ᵐ x ∂m, 0 < cellSize p j ((p j).g x) := by
  let g := (p j).g
  have hg : Measurable g := bin_m (p j) id
  have hp (i : κ) : ∀ᵐ x ∂m, g x = i → m.map g {i} ≠ 0 := by
    by_cases hi : m.map g {i} = 0
    · rw [Measure.map_apply hg (measurableSet_singleton _)] at hi
      filter_upwards [show ∀ᵐ x ∂m, x ∉ g ⁻¹' {i} from ae_iff.mpr (by simp only [not_not];exact hi)] with x hx h'
      exact (hx h').elim
    exact ae_of_all _ fun _ _ => hi
  filter_upwards [(ae_ball_iff (p j).count).mpr (fun i _ => hp i)] with x hx
  exact ENNReal.toReal_pos (hx _ ((p j).hg x) rfl) (measure_ne_top _ _)


def collision (j : ℕ) := ∑' i : (p j).T, cellSize p j i.val ^ 3

theorem cube_mean (j : ℕ) :
    (∫ x, cellSize p j ((p j).g x) ^ 2 ∂m) = collision p j := by
  let g := (p j).g
  let D := fun i : (p j).T => {x | g x = i.val}
  let F := fun x => cellSize p j (g x) ^ 2
  let : Countable (p j).T := (p j).count.to_subtype
  have hg : Measurable g := bin_m (p j) id
  have hm (i : (p j).T) : MeasurableSet (D i) := hg (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i k hik
    exact Set.disjoint_left.mpr fun _ hi hk => hik (Subtype.ext (hi.symm.trans hk))
  have hu : m.restrict (⋃ i, D i) = m := by
    rw [show ⋃ i, D i = Set.univ from Set.eq_univ_of_forall
      fun x => Set.mem_iUnion.mpr ⟨⟨_,(p j).hg x⟩,rfl⟩,Measure.restrict_univ]
  have hF : Measurable F := bin_m (p j) (fun i => cellSize p j i ^ 2)
  have hi : Integrable F m := by
    refine bounded_int m hF (M:=1^2) fun x => ?_
    unfold F
    rw [abs_pow,abs_of_nonneg (show 0 ≤ cellSize p j (g x) from measureReal_nonneg)]
    exact pow_le_pow_left₀ measureReal_nonneg measureReal_le_one _
  refine (show ∫ x, F x ∂m = ∫ x in ⋃ i, D i, F x ∂m by rw [hu]).trans ?_
  rw [integral_iUnion hm hd hi.integrableOn]
  apply tsum_congr
  intro i
  refine Eq.trans (setIntegral_congr_fun (hm i) (g:=fun _ => cellSize p j i.val ^ 2) ?_) ?_
  · intro x hx
    unfold F
    rw [show g x = i.val from hx]
  have he : m.real (D i) = cellSize p j i.val := by
    unfold cellSize
    rw [measureReal_def,measureReal_def,Measure.map_apply hg (measurableSet_singleton _)]
    rfl
  rw [setIntegral_const,smul_eq_mul,he]
  ring

theorem mass_diverges (hd : ¬ Summable (collision p)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => m),
      ¬ Summable fun j => cellSize p j (packet p x j) ^ 2 := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  let f := fun (j : ℕ) (u : ℝ) => cellSize p j ((p j).g u) ^ 2
  let Y := fun j (x : Scales) => f j (x j)
  have hf (j : ℕ) : Measurable (f j) := bin_m (p j) (fun i => cellSize p j i ^ 2)
  have hi : iIndepFun Y P := iIndepFun_infinitePi (X:=f) hf
  have hm (j) : Measurable (Y j) := (hf j).comp (measurable_pi_apply _)
  have hb (j : ℕ) (x : Scales) : Y j x ∈ Set.Icc (0:ℝ) 1 := by
    have h : cellSize p j ((p j).g (x j)) ≤ 1 := measureReal_le_one
    have h' : 0 ≤ cellSize p j ((p j).g (x j)) := measureReal_nonneg
    exact ⟨sq_nonneg _,by unfold Y f;nlinarith⟩
  refine divergence_ae hm hi hb ?_
  intro ht
  apply hd
  refine ht.congr ?_
  intro j
  have he : (∫ x, Y j x ∂P) = ∫ u, f j u ∂m := by
    have hj := measurePreserving_eval_infinitePi (fun _ : ℕ => m) j
    have h := integral_map (μ:=P) hj.measurable.aemeasurable (hf j).aestronglyMeasurable
    rw [hj.map_eq] at h
    exact h.symm
  exact he.trans (cube_mean p j)

theorem cap_diverges (r : Resets) {C : ℝ} (hC : 0 < C) (hs : countCap p r C)
    (hd : ¬ Summable fun k => exp (-2*r.g (r.s k))) :
    ¬ Summable (collision p) := by
  intro ht
  apply hd
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
    ((ht.comp_injective r.mono.injective).mul_left (8*C^2))
  intro k
  let j := r.s k
  let g := r.g j
  obtain ⟨s,h₁,h₂⟩ := hs k
  have hw : (s.card:ℝ)*(exp (-g)/C) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hC,one_mul]
    have hh := mul_le_mul_of_nonneg_right h₂ (exp_pos (-g)).le
    change _ ≤ C*exp g * exp (-g) at hh
    rwa [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at hh
  have hm' := cell_mean p j s h₁ (by positivity) hw
  change exp (-2*g) ≤ 8*C^2*collision p j
  rw [← cube_mean p j,show -2*g = -g + -g by ring,exp_add]
  rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero hC.ne')] at hm'
  linarith

theorem typical_sizes (hd : ¬ Summable (collision p))
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν) :
    ∀ᵐ w ∂ν, (∀ j, 0 < cellSize p j (w j)) ∧
      ¬ Summable fun j => cellSize p j (w j) ^ 2 := by
  let P := Measure.infinitePi (fun _ : ℕ => m)
  let J := condDistrib id (packet p) P
  have hJ : ν ⊗ₘ J = P.map (fun x => (packet p x,x)) := by
    rw [← hf.map_eq]
    exact compProd_map_condDistrib hf.measurable.aemeasurable measurable_id.aemeasurable
  have hj : MeasurePreserving Prod.snd (ν ⊗ₘ J) P := by
    refine ⟨measurable_snd,?_⟩
    rw [hJ,Measure.map_map measurable_snd (show Measurable (fun x => (packet p x,x)) from
      hf.measurable.prodMk measurable_id)]
    exact Measure.map_id
  have h (j : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => m) j).quasiMeasurePreserving.ae
    (positive_cells p j)
  have hp := hj.quasiMeasurePreserving.ae ((ae_all_iff.mpr h).and (mass_diverges p hd))
  have hr : ∀ᵐ z ∂ν ⊗ₘ J, packet p z.2 = z.1 := by
    rw [hJ]
    have hm : Measurable (fun x => (packet p x,x)) := hf.measurable.prodMk measurable_id
    exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      (hf.measurable.comp measurable_snd) measurable_fst)).mpr (ae_of_all _ fun _ => rfl)
  filter_upwards [Measure.ae_ae_of_ae_compProd (hr.and hp)] with w hw
  obtain ⟨x,hh,h₁,h₂⟩ := hw.exists
  change packet p x = w at hh
  rw [← hh]
  exact ⟨h₁,h₂⟩

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [StandardBorelSpace A]
    [Fintype A] [Fintype I]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (b : Rows I A) (O : Set ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem cubic_triviality (l : BandLaw m) (hq : ∀ j ∈ O, q j = b.ref)
    (hd : ¬ Summable (collision p))
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    {K : Kernel (ℕ → κ) (Physical A)} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = (b.experiment O q (fun _ => m) μ hq).map (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂ν, ∀ U : Set (Letters A), InCompletedTail ((K w).map Prod.snd) U →
      (K w).map Prod.snd U = 0 ∨ (K w).map Prod.snd Uᶜ = 0 := by
  have ht := typical_sizes p hd hf
  have hu := fiber_product p hf μ (cOut b O hq) hk
  filter_upwards [ht,hu,ae_all_iff.mpr (fun j => cell_ac p j hf)] with w hw hpr hca
  let d : Spread (fun j => cellLaw p j w) := {
    w := fun j => cellSize p j (w j)
    K := 2*l.d*l.M
    B := l.H
    hw := hw.1
    hK := mul_nonneg (mul_nonneg (by norm_num) (l.ha.le.trans l.had)) l.height
    hq := fun j => spread_cell p l j w (hw.1 j)
    hB := fun j => (hca j).ae_le (l.positive.mono fun _ h => h.2)
    hdv := hw.2
  }
  rw [hpr]
  intro U hU
  exact drift_fiber b O hq l _ d hca μ hU

theorem nonsummable_widths (l : BandLaw m) (r : Resets) (hq : ∀ j ∈ O, q j = b.ref)
    {C : ℝ} (hC : 0 < C) (hs : countCap p r C)
    (hd : ¬ Summable fun k => exp (-2*r.g (r.s k)))
    {ν : Measure (ℕ → κ)} [IsProbabilityMeasure ν]
    (hf : MeasurePreserving (packet p) (Measure.infinitePi fun _ : ℕ => m) ν)
    {K : Kernel (ℕ → κ) (Physical A)} [IsMarkovKernel K]
    (hk : ν ⊗ₘ K = (b.experiment O q (fun _ => m) μ hq).map (fun z => (packet p z.1.1,z))) :
    ∀ᵐ w ∂ν, ∀ U : Set (Letters A), InCompletedTail ((K w).map Prod.snd) U →
      (K w).map Prod.snd U = 0 ∨ (K w).map Prod.snd Uᶜ = 0 := by
  exact cubic_triviality p b O μ l hq (cap_diverges p r hC hs hd) hf hk

end Irregular.Recovery
end
end
#print axioms Irregular.Recovery.decode_event
#print axioms Irregular.Recovery.recover_tail
#print axioms Irregular.Recovery.decode_close
#print axioms Irregular.Recovery.near_win
#print axioms Irregular.Recovery.score_match
#print axioms Irregular.Recovery.rival_hits
#print axioms Irregular.Recovery.agree
#print axioms Irregular.Recovery.recovery_criterion
#print axioms Irregular.Recovery.score_windows
#print axioms Irregular.Recovery.actual_passes
#print axioms Irregular.Recovery.cost_nonneg
#print axioms Irregular.Recovery.cost_pos
#print axioms Irregular.Recovery.root_mass
#print axioms Irregular.Recovery.duel_mean
#print axioms Irregular.Recovery.mass_pos
#print axioms Irregular.Recovery.duel_log
#print axioms Irregular.Recovery.contrast_tail
#print axioms Irregular.Recovery.row_period
#print axioms Irregular.Recovery.row_right
#print axioms Irregular.Recovery.affine_rigidity
#print axioms Irregular.Recovery.shift_exists
#print axioms Irregular.Recovery.shift_cover
#print axioms Irregular.Recovery.dense_compact
#print axioms Irregular.Recovery.shift_volume
#print axioms Irregular.Recovery.diff_meas
#print axioms Irregular.Recovery.row_separation
#print axioms Irregular.Recovery.gap
#print axioms Irregular.Recovery.cost_symm
#print axioms Irregular.Recovery.cost_m
#print axioms Irregular.Recovery.one_step
#print axioms Irregular.Recovery.iterate
#print axioms Irregular.Recovery.guarded_product
#print axioms Irregular.Recovery.contest_tail
#print axioms Irregular.Recovery.check_score
#print axioms Irregular.Recovery.measurable_contest
#print axioms Irregular.Recovery.contest_probability
#print axioms Irregular.Recovery.mix
#print axioms Irregular.Recovery.phase_m
#print axioms Irregular.Recovery.fast_m
#print axioms Irregular.Recovery.fast_past
#print axioms Irregular.Recovery.ordered_pair
#print axioms Irregular.Recovery.race_meas
#print axioms Irregular.Recovery.race_bound
#print axioms Irregular.Recovery.ratio_mem
#print axioms Irregular.Recovery.ratio_count
#print axioms Irregular.Recovery.ratio_positive
#print axioms Irregular.Recovery.threshold
#print axioms Irregular.Recovery.polynomial_union
#print axioms Irregular.Recovery.no_races
#print axioms Irregular.Recovery.past_large
#print axioms Irregular.Recovery.no_contest
#print axioms Irregular.Recovery.positive_cutScale
#print axioms Irregular.Recovery.avoid_ratios
#print axioms Irregular.Recovery.avoids_meas
#print axioms Irregular.Recovery.avoid_many
#print axioms Irregular.Recovery.rest_large
#print axioms Irregular.Recovery.protected_ratios
#print axioms Irregular.Recovery.restrict_test
#print axioms Irregular.Recovery.proxy_contest
#print axioms Irregular.Recovery.separation
#print axioms Irregular.Recovery.shadow
#print axioms Irregular.Recovery.speed_bounds
#print axioms Irregular.Recovery.reduce_integer
#print axioms Irregular.Recovery.small_tolerance
#print axioms Irregular.Recovery.free_of_separated
#print axioms Irregular.Recovery.short_relations
#print axioms Irregular.Recovery.cuts_card
#print axioms Irregular.Recovery.dates_equiv
#print axioms Irregular.Recovery.one_piece
#print axioms Irregular.Recovery.floor_spec
#print axioms Irregular.Recovery.window_mono
#print axioms Irregular.Recovery.small_piece
#print axioms Irregular.Recovery.discard_bound
#print axioms Irregular.Recovery.retained_free
#print axioms Irregular.Recovery.amplify
#print axioms Irregular.Recovery.amplify_free
#print axioms Irregular.Recovery.code_bounds
#print axioms Irregular.Recovery.lost_dates
#print axioms Irregular.Recovery.buffer_pow
#print axioms Irregular.Recovery.buffer_large
#print axioms Irregular.Recovery.buffer_log
#print axioms Irregular.Recovery.high_modes
#print axioms Irregular.Recovery.average_meas
#print axioms Irregular.Recovery.many_int
#print axioms Irregular.Recovery.resample_mul
#print axioms Irregular.Recovery.adapt_subset
#print axioms Irregular.Recovery.many_nn
#print axioms Irregular.Recovery.many_past
#print axioms Irregular.Recovery.many_drop
#print axioms Irregular.Recovery.average_bound
#print axioms Irregular.Recovery.excess_bound
#print axioms Irregular.Recovery.many_weight
#print axioms Irregular.Recovery.many_reweight
#print axioms Irregular.Recovery.many_err
#print axioms Irregular.Recovery.two_date_step
#print axioms Irregular.Recovery.two_date_product
#print axioms Irregular.Recovery.band_succ
#print axioms Irregular.Recovery.band_bound
#print axioms Irregular.Recovery.tail_energy
#print axioms Irregular.Recovery.dilated_energy
#print axioms Irregular.Recovery.density_zero
#print axioms Irregular.Recovery.square_density
#print axioms Irregular.Recovery.complex_young
#print axioms Irregular.Recovery.young_pair
#print axioms Irregular.Recovery.young_change
#print axioms Irregular.Recovery.project_energy
#print axioms Irregular.Recovery.factor_nn
#print axioms Irregular.Recovery.dilation_bound
#print axioms Irregular.Recovery.truncate_pair
#print axioms Irregular.Recovery.signal_sq
#print axioms Irregular.Recovery.char_eq
#print axioms Irregular.Recovery.char_cont
#print axioms Irregular.Recovery.char_cost_nn
#print axioms Irregular.Recovery.char_energy
#print axioms Irregular.Recovery.char_first
#print axioms Irregular.Recovery.wave_mul
#print axioms Irregular.Recovery.phase_int
#print axioms Irregular.Recovery.pair_wave
#print axioms Irregular.Recovery.char_norm
#print axioms Irregular.Recovery.modes_bound
#print axioms Irregular.Recovery.char_int
#print axioms Irregular.Recovery.modes_int
#print axioms Irregular.Recovery.modes_estimate
#print axioms Irregular.Recovery.wave_nonzero
#print axioms Irregular.Recovery.active_card
#print axioms Irregular.Recovery.active_coeff
#print axioms Irregular.Recovery.active_small
#print axioms Irregular.Recovery.pair_gap
#print axioms Irregular.Recovery.major_bound
#print axioms Irregular.Recovery.major_int
#print axioms Irregular.Recovery.major_cost
#print axioms Irregular.Recovery.cross_bounds
#print axioms Irregular.Recovery.cross_eq
#print axioms Irregular.Recovery.row_center
#print axioms Irregular.Recovery.cross_meas
#print axioms Irregular.Recovery.cross_int
#print axioms Irregular.Recovery.avg_eq
#print axioms Irregular.Recovery.cross_major
#print axioms Irregular.Recovery.major_cross_int
#print axioms Irregular.Recovery.major_cross_cost
#print axioms Irregular.Recovery.clear_meas
#print axioms Irregular.Recovery.clear_high
#print axioms Irregular.Recovery.cross_excess
#print axioms Irregular.Recovery.phase_past
#print axioms Irregular.Recovery.phase_today
#print axioms Irregular.Recovery.phase_two
#print axioms Irregular.Recovery.phase_before
#print axioms Irregular.Recovery.joint_adapted
#print axioms Irregular.Recovery.fresh_excess
#print axioms Irregular.Recovery.joint_moment
#print axioms Irregular.Recovery.letter_moment
#print axioms Irregular.Recovery.letter_tail
#print axioms Irregular.Recovery.trial_meas
#print axioms Irregular.Recovery.trial_bound
#print axioms Irregular.Recovery.absorb_square
#print axioms Irregular.Recovery.quarter_summable
#print axioms Irregular.Recovery.price_sum
#print axioms Irregular.Recovery.buffer_le
#print axioms Irregular.Recovery.lost_budget
#print axioms Irregular.Recovery.product_constant
#print axioms Irregular.Recovery.kept_spec
#print axioms Irregular.Recovery.no_trials
#print axioms Irregular.Recovery.price_remains
#print axioms Irregular.Recovery.around
#print axioms Irregular.Recovery.force_trial
#print axioms Irregular.Recovery.physical_exclusion
#print axioms Irregular.Recovery.physical_recovery
#print axioms Irregular.Recovery.bin_m
#print axioms Irregular.Recovery.mean_m
#print axioms Irregular.Recovery.noise_m
#print axioms Irregular.Recovery.mean_int
#print axioms Irregular.Recovery.mean_eq
#print axioms Irregular.Recovery.noise_bound
#print axioms Irregular.Recovery.noise_zero
#print axioms Irregular.Recovery.sums_martingale
#print axioms Irregular.Recovery.sum_L1
#print axioms Irregular.Recovery.series_limit
#print axioms Irregular.Recovery.centered_series
#print axioms Irregular.Recovery.envelope_series
#print axioms Irregular.Recovery.position
#print axioms Irregular.Recovery.packet_m
#print axioms Irregular.Recovery.packet_narrow
#print axioms Irregular.Recovery.centered_fibers
#print axioms Irregular.Recovery.packet_update
#print axioms Irregular.Recovery.change_first
#print axioms Irregular.Recovery.position_density
#print axioms Irregular.Recovery.shifted_log_avoids
#print axioms Irregular.Recovery.avoid_slices
#print axioms Irregular.Recovery.fixed_avoids
#print axioms Irregular.Recovery.full_ac
#print axioms Irregular.Recovery.exp_density
#print axioms Irregular.Recovery.bin_density_recovery
#print axioms Irregular.Recovery.extend_joint
#print axioms Irregular.Recovery.extend_indep
#print axioms Irregular.Recovery.extend_obs
#print axioms Irregular.Recovery.pkt_refresh
#print axioms Irregular.Recovery.resample_cell
#print axioms Irregular.Recovery.refresh_packet
#print axioms Irregular.Recovery.refresh_product
#print axioms Irregular.Recovery.conditional_scales
#print axioms Irregular.Recovery.cell_ac
#print axioms Irregular.Recovery.fiber_product
#print axioms Irregular.Recovery.tail_transfer
#print axioms Irregular.Recovery.rebuild_m
#print axioms Irregular.Recovery.clean_total
#print axioms Irregular.Recovery.rebuild_phase
#print axioms Irregular.Recovery.certain
#print axioms Irregular.Recovery.section_tail
#print axioms Irregular.Recovery.section_event
#print axioms Irregular.Recovery.stable_result
#print axioms Irregular.Recovery.event_model
#print axioms Irregular.Recovery.upper_fiber
#print axioms Irregular.Recovery.bin_tail_equality
#print axioms Irregular.Recovery.slope_separation
#print axioms Irregular.Recovery.slope_cover
#print axioms Irregular.Recovery.concentrated_bad
#print axioms Irregular.Recovery.slope_energy
#print axioms Irregular.Recovery.slope_vanish
#print axioms Irregular.Recovery.projection_budget
#print axioms Irregular.Recovery.proj_m
#print axioms Irregular.Recovery.bounded_int
#print axioms Irregular.Recovery.proj_bound
#print axioms Irregular.Recovery.proj_mean
#print axioms Irregular.Recovery.component_m
#print axioms Irregular.Recovery.component_bound
#print axioms Irregular.Recovery.component_zero
#print axioms Irregular.Recovery.component_cross
#print axioms Irregular.Recovery.component_moment
#print axioms Irregular.Recovery.component_budget
#print axioms Irregular.Recovery.slope_avg
#print axioms Irregular.Recovery.drift_zero
#print axioms Irregular.Recovery.box_m
#print axioms Irregular.Recovery.box_bound
#print axioms Irregular.Recovery.slice_int
#print axioms Irregular.Recovery.box_diff
#print axioms Irregular.Recovery.box_lip
#print axioms Irregular.Recovery.box_additive
#print axioms Irregular.Recovery.box_error
#print axioms Irregular.Recovery.box_taylor
#print axioms Irregular.Recovery.equal_early
#print axioms Irregular.Recovery.early_cylinder
#print axioms Irregular.Recovery.equal_sections
#print axioms Irregular.Recovery.equal_all
#print axioms Irregular.Recovery.box_derivative
#print axioms Irregular.Recovery.box_continuous
#print axioms Irregular.Recovery.every_length
#print axioms Irregular.Recovery.vertical_constant
#print axioms Irregular.Recovery.orbit_clean
#print axioms Irregular.Recovery.mean_tail
#print axioms Irregular.Recovery.fixed_start
#print axioms Irregular.Recovery.additive_zero_one
#print axioms Irregular.Recovery.canon_m
#print axioms Irregular.Recovery.canon_phase
#print axioms Irregular.Recovery.phase_change
#print axioms Irregular.Recovery.drift_model
#print axioms Irregular.Recovery.drift_fiber
#print axioms Irregular.Recovery.log_small
#print axioms Irregular.Recovery.spread_cell
#print axioms Irregular.Recovery.cell_mean
#print axioms Irregular.Recovery.divergence_ae
#print axioms Irregular.Recovery.positive_cells
#print axioms Irregular.Recovery.cube_mean
#print axioms Irregular.Recovery.mass_diverges
#print axioms Irregular.Recovery.cap_diverges
#print axioms Irregular.Recovery.typical_sizes
#print axioms Irregular.Recovery.cubic_triviality
#print axioms Irregular.Recovery.nonsummable_widths
