import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Real
noncomputable section
namespace Lacunary

/-- Two deterministic cutoffs. The outer cutoff n must cover the last
partial cycle. The inner cutoff m uses only complete cycles. -/
structure CycleWindow where
  a : ℝ
  b : ℝ
  μ : ℝ
  d : ℝ
  m : ℕ
  n : ℕ
  f : ℝ → ℝ
  κ : ℝ
  η : ℝ
  ζ : ℝ
  wide : exp a + 1 ≤ exp b
  step : 0 < μ
  scale : μ ≤ d
  order : m ≤ n
  inner : a + m*μ + 2*d ≤ b
  outer : b + 2*d ≤ a + n*μ
  osc : ∀ i < n, ∀ s ∈ Icc a b, |s - (a + i*μ)| ≤ 3*d →
    |f s - f (a + i*μ)| ≤ ζ

namespace CycleWindow
variable (G : CycleWindow)

def sample (j : ℕ) : Prop := exp G.a ≤ j ∧ (j:ℝ) ≤ exp G.b

def survives (Y e : ℕ → ℝ) : Prop :=
  ∀ j, G.sample j → Y j ≤ G.f (log j) + e j

def near (X : ℝ → ℝ) (Y : ℕ → ℝ) : Prop :=
  ∀ s ∈ Icc G.a G.b, ∀ j, G.sample j → |exp s - j| ≤ 1 →
    |(X s - G.f s) - (Y j - G.f (log j))| ≤ G.η

def starts (t : ℕ → ℝ) : Prop :=
  ∀ i ≤ G.n, |t i - (G.a + i*G.μ)| ≤ 2*G.d

def initial (t : ℕ → ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc G.a G.b, s ≤ t 0 → X s ≤ G.f s - (G.κ + G.η)

def level (i : ℕ) (u : ℝ) : ℝ := G.f (G.a + i*G.μ) + u
def shift : ℝ := G.κ + G.η + G.ζ

/-- A nearby integer exists even at the nonintegral endpoints. -/
theorem integer_net {s : ℝ} (hs : s ∈ Icc G.a G.b) :
    ∃ j, G.sample j ∧ |exp s - j| ≤ 1 := by
  have ha := exp_le_exp.mpr hs.1
  have hb := exp_le_exp.mpr hs.2
  have hf := Nat.floor_le (exp_pos s).le
  have hu := Nat.lt_floor_add_one (exp s)
  by_cases h : exp G.a ≤ (⌊exp s⌋₊:ℝ)
  · exact ⟨_,⟨h,hf.trans hb⟩,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hc := Nat.ceil_lt_add_one (exp_pos G.a).le
  have hl := Nat.le_ceil (exp G.a)
  exact ⟨⌈exp G.a⌉₊,⟨hl,hc.le.trans G.wide⟩,abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma close {t : ℕ → ℝ} (ht : G.starts t) {i : ℕ} (hi : i < G.n)
    {s : ℝ} (hs : s ∈ Icc (t i) (t (i+1))) :
    |s - (G.a + i*G.μ)| ≤ 3*G.d := by
  have hl := (abs_le.mp (ht i hi.le)).1
  have hu := (abs_le.mp (ht (i+1) hi)).2
  push_cast at hu
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2,G.scale,G.step]

private lemma cover (t : ℕ → ℝ) (k : ℕ) {s : ℝ} (h : s ≤ t k) :
    s ≤ t 0 ∨ ∃ i < k, s ∈ Icc (t i) (t (i+1)) := by
  induction k with
  | zero => exact Or.inl h
  | succ k ih =>
    by_cases h' : s ≤ t k
    · rcases ih h' with ha | ⟨i,hi,hu⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i,by omega,hu⟩
    exact Or.inr ⟨k,by omega,le_of_not_ge h',h⟩

/-- The maximum is taken over each entire closed cycle, including
the part beyond the test interval. The cycle clock may be random. -/
def peaks (t M : ℕ → ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ i < G.n, IsGreatest (X '' Icc (t i) (t (i+1))) (M i)

theorem outer_implies_walk (t M : ℕ → ℝ) (X : ℝ → ℝ) (Y e : ℕ → ℝ)
    (he : ∀ j, G.sample j → |e j| ≤ G.κ)
    (ht : G.starts t) (hx : G.near X Y) (hp : G.peaks t M X)
    (hd : G.initial t X) (hm : ∀ i < G.n, M i ≤ G.level i (-G.shift)) :
    G.survives Y e := by
  intro j hj
  have hj0 := (exp_pos _).trans_le hj.1
  have hs : log (j:ℝ) ∈ Icc G.a G.b :=
    ⟨(le_log_iff_exp_le hj0).mpr hj.1,(log_le_iff_le_exp hj0).mpr hj.2⟩
  have hb : G.b ≤ t G.n := by linarith [(abs_le.mp (ht G.n le_rfl)).1,G.outer]
  have low : X (log j) ≤ G.f (log j) - (G.κ + G.η) := by
    rcases cover t G.n (hs.2.trans hb) with h | ⟨i,hi,h⟩
    · exact hd _ hs h
    have hu := (hp i hi).2 (show X (log j) ∈ X '' Icc (t i) (t (i+1)) from ⟨_,h,rfl⟩)
    have ho := (abs_le.mp (G.osc i hi _ hs (G.close ht hi h))).1
    have hmi := hm i hi
    unfold level shift at hmi
    linarith
  have hn := (abs_le.mp (hx _ hs j hj (by rw [exp_log hj0, sub_self,abs_zero]; norm_num))).1
  linarith [(abs_le.mp (he j hj)).1]

theorem walk_implies_inner (t M : ℕ → ℝ) (X : ℝ → ℝ) (Y e : ℕ → ℝ)
    (he : ∀ j, G.sample j → |e j| ≤ G.κ)
    (ht : G.starts t) (hx : G.near X Y) (hp : G.peaks t M X)
    (ha : G.a ≤ t 0) (hmono : Monotone t) (hw : G.survives Y e) :
    ∀ i < G.m, M i ≤ G.level i G.shift := by
  intro i hi
  have hi' := hi.trans_le G.order
  obtain ⟨s,hs,hm⟩ := (hp i hi').1
  have hb : t G.m ≤ G.b := by linarith [(abs_le.mp (ht G.m G.order)).2,G.inner]
  have hg : s ∈ Icc G.a G.b :=
    ⟨ha.trans ((hmono (Nat.zero_le i)).trans hs.1),hs.2.trans ((hmono hi).trans hb)⟩
  obtain ⟨j,hj,h⟩ := G.integer_net hg
  have hn := (abs_le.mp (hx _ hg j hj h)).2
  have ho := (abs_le.mp (G.osc i hi' _ hg (G.close ht hi' hs))).2
  unfold level shift
  linarith [hw j hj,(abs_le.mp (he j hj)).2]

end CycleWindow
end Lacunary
