import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Set
noncomputable section
namespace Lacunary

private theorem bound_step {f : ℝ → ℝ} {x y z D : ℝ}
    (hf : ∀ t ∈ uIcc x y, DifferentiableAt ℝ f t)
    (hD : ∀ t ∈ uIcc x y, |deriv f t| ≤ D) (hd : 0 ≤ D) (hz : z ∈ uIcc x y) :
    |f z - f x| ≤ D * |y-x| := by
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le hf
    (C := D) (fun t ht => by rw [Real.norm_eq_abs]; exact hD t ht) left_mem_uIcc hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hd)

/-- Three applications of the one-dimensional mean value inequality.
The third derivative need only be bounded on the intervening segment. -/
theorem generator_taylor {F : ℝ → ℝ} {x y D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ t ∈ uIcc x y, DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t ∧
      DifferentiableAt ℝ (deriv (deriv F)) t ∧ |deriv (deriv (deriv F)) t| ≤ D) :
    |F y - F x - deriv F x * (y-x) - deriv (deriv F) x / 2 * (y-x)^2| ≤
      D * |y-x|^3 := by
  let b := deriv (deriv F) x
  let g (t : ℝ) := deriv F t - b*(t-x)
  let f (t : ℝ) := F t - deriv F x * (t-x) - b/2*(t-x)^2
  have dg (t : ℝ) (ht : t ∈ uIcc x y) : HasDerivAt g (deriv (deriv F) t - b) t := by
    simpa only [g,mul_one] using!
      (hf t ht).2.1.hasDerivAt.sub (((hasDerivAt_id' t).sub_const x).const_mul b)
  have df (t : ℝ) (ht : t ∈ uIcc x y) : HasDerivAt f (g t - deriv F x) t := by
    have d := (hasDerivAt_id' t).sub_const x
    have h := ((hf t ht).1.hasDerivAt.sub (d.const_mul (deriv F x))).sub
      ((d.pow 2).const_mul (b/2))
    convert h using 1
    simp [g]
    ring
  have hu (z : ℝ) (hz : z ∈ uIcc x y) : |deriv g z| ≤ D * |y-x| := by
    rw [(dg z hz).deriv]
    exact bound_step (f := deriv (deriv F)) (fun t ht => (hf t ht).2.2.1)
      (fun t ht => (hf t ht).2.2.2) hd hz
  have hv (z : ℝ) (hz : z ∈ uIcc x y) : |deriv f z| ≤ D * |y-x| * |y-x| := by
    rw [(df z hz).deriv, show deriv F x = g x by simp [g]]
    exact bound_step (fun t ht => (dg t ht).differentiableAt) hu (by positivity) hz
  have hw := bound_step (fun t ht => (df t ht).differentiableAt) hv
    (by positivity) right_mem_uIcc
  rw [show D * |y-x|^3 = D * |y-x| * |y-x| * |y-x| by ring]
  convert hw using 2
  unfold f b
  ring
private lemma step_shrink {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) :
    0 ≤ 1 - √(1-h^2) ∧ 1 - √(1-h^2) ≤ h^2 ∧
    (1 - √(1-h^2))^2 = 2*(1 - √(1-h^2)) - h^2 := by
  have ha : 0 ≤ 1 - h^2 := by nlinarith
  have hb := sq_sqrt ha
  have hc := sqrt_nonneg (1-h^2)
  have hu : √(1-h^2) ≤ 1 := by nlinarith
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

/-- A one-sided bound on the pre-update position controls the entire
segment. In particular there is no left cutoff on the potential. -/
theorem generator_segment {x z h R : ℝ} (hR : 1 ≤ R) (hx : x ≤ R) (hz : |z| ≤ R)
    (hh : 0 ≤ h) (hh' : h ≤ 1) {t : ℝ} (ht : t ∈ uIcc x (√(1-h^2)*x+h*z)) :
    t ≤ 2*R := by
  have hu : √(1-h^2) ≤ 1 := by linarith [(step_shrink hh hh').1]
  have ha := mul_le_mul_of_nonneg_left hx (sqrt_nonneg (1-h^2))
  have hb := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ R)
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hh
  have hd := mul_le_mul_of_nonneg_right hh' (by linarith : 0 ≤ R)
  exact ht.2.trans (sup_le (by linarith) (by linarith))

private theorem generator_decomp {x z h R D a b : ℝ}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hx : |x| *h ≤ R) (hz : |z| ≤ R)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (he : b = x*a+2) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    let d := √(1-h^2)*x+h*z - x
    |d| ≤ 2*R*h ∧
    |(a*d + b/2*d^2) - a*z*h - b/2*(z^2-1)*h^2 - h^2| ≤
      2*R*|x| *D*h^3 := by
  intro d
  let u := 1 - √(1-h^2)
  have hr : 0 ≤ R := by linarith
  obtain ⟨hu,hq,heq⟩ := step_shrink hh hh'
  change 0 ≤ u at hu
  change u ≤ h^2 at hq
  change u^2 = 2*u - h^2 at heq
  have hd : d = h*z - u*x := by unfold d u; ring
  have h1 : |u*x| ≤ h^2*|x| := by
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have h2 : |h*z| ≤ R*h := by
    rw [abs_mul,abs_of_nonneg hh,mul_comm R]
    exact mul_le_mul_of_nonneg_left hz hh
  have h3 : |d| ≤ 2*R*h := by
    rw [hd]
    have hu' : |u*x| ≤ R*h := h1.trans (by
      rw [show h^2 * |x| = |x| *h*h by ring]
      exact mul_le_mul_of_nonneg_right hx hh)
    have hab := abs_sub (h*z) (u*x)
    linarith
  refine ⟨h3,?_⟩
  have diff : (a*d + b/2*d^2) - a*z*h - b/2*(z^2-1)*h^2 - h^2 =
      -(a*(u^2)*x)/2 - (b*(u*x)*(d+h*z))/2 := by
    rw [heq,hd,he]
    ring
  have sum : |d+h*z| ≤ 3*R*h := by linarith [abs_add_le d (h*z)]
  have ha' : |a*u^2*x| ≤ D*h^3*|x| := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg hu]
    have hl : u^2 ≤ h^3 := calc
      u^2 ≤ (h^2)^2 := pow_le_pow_left₀ hu hq 2
      _ = h^3*h := by ring
      _ ≤ h^3 := mul_le_of_le_one_right (by positivity) hh'
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha hl (sq_nonneg _) hD) (abs_nonneg _)
  have hb' : |b*(u*x)*(d+h*z)| ≤ D*(h^2*|x|)*(3*R*h) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hb h1 (abs_nonneg _) hD) sum (abs_nonneg _) (by positivity)
  rw [diff]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hr' := mul_le_mul_of_nonneg_left hR (show 0 ≤ D*h^3*|x| by positivity)
  linarith only [ha',hb',hr']

private theorem generator_master {F : ℝ → ℝ} {x z h R D : ℝ}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hx : |x| * h ≤ R) (hz : |z| ≤ R)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hODE : deriv (deriv F) x = x * deriv F x + 2)
    (hder : ∀ t ∈ uIcc x (√(1-h^2)*x+h*z), DifferentiableAt ℝ F t ∧
      DifferentiableAt ℝ (deriv F) t ∧ DifferentiableAt ℝ (deriv (deriv F)) t ∧
      |deriv F t| ≤ D ∧ |deriv (deriv F) t| ≤ D ∧ |deriv (deriv (deriv F)) t| ≤ D)
    {C : ℝ} (hc : 1 ≤ C) (hxc : |x| ≤ R*C) :
    |F (√(1-h^2)*x+h*z) - F x - deriv F x * z*h -
      deriv (deriv F) x / 2 * (z^2-1)*h^2 - h^2| ≤ 12*R^3*D*C*h^3 := by
  have hr : 0 ≤ R := by linarith
  have hC : 0 ≤ C := by linarith
  obtain ⟨ha,hb,_⟩ := (hder x left_mem_uIcc).2.2.2
  have ht := generator_taylor (x := x) (y := √(1-h^2)*x+h*z) (F := F) hD
    (fun t h => ⟨(hder t h).1,(hder t h).2.1,(hder t h).2.2.1,(hder t h).2.2.2.2.2⟩)
  obtain ⟨hd,he⟩ := generator_decomp hR hD hx hz hh hh' hODE ha hb
  have hm := ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hd 3) hD)
  let d := √(1-h^2)*x+h*z - x
  let u := F (√(1-h^2)*x+h*z) - F x - deriv F x*d - deriv (deriv F) x / 2*d^2
  let v := (deriv F x*d + deriv (deriv F) x/2*d^2) -
      deriv F x * z*h - deriv (deriv F) x/2*(z^2-1)*h^2 - h^2
  have hsum : F (√(1-h^2)*x+h*z) - F x - deriv F x * z*h -
      deriv (deriv F) x / 2 * (z^2-1)*h^2 - h^2 = u+v := by
    unfold u v
    ring
  rw [hsum]
  refine (abs_add_le u v).trans ((add_le_add hm he).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*R^3*D*h^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hxc (show 0 ≤ 2*R*D*h^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*R^2*D*C*h^3 by positivity)
  have h₄ : 0 ≤ 2*R^3*D*C*h^3 := by positivity
  linarith only [h₁,h₂,h₃,h₄]

/-- The OU generator step with a second-moment weight. The assumption
on x allows a large negative excursion before the first crossing. -/
theorem local_generator_error_weighted {F : ℝ → ℝ} {x z h R D : ℝ}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hx : |x| * h ≤ R) (hz : |z| ≤ R)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hODE : deriv (deriv F) x = x * deriv F x + 2)
    (hder : ∀ t ∈ uIcc x (√(1-h^2)*x+h*z), DifferentiableAt ℝ F t ∧
      DifferentiableAt ℝ (deriv F) t ∧ DifferentiableAt ℝ (deriv (deriv F)) t ∧
      |deriv F t| ≤ D ∧ |deriv (deriv F) t| ≤ D ∧ |deriv (deriv (deriv F)) t| ≤ D) :
    |F (√(1-h^2)*x+h*z) - F x - deriv F x * z*h -
      deriv (deriv F) x / 2 * (z^2-1)*h^2 - h^2| ≤ 12*R^3*D*(1+x^2)*h^3 := by
  apply generator_master hR hD hx hz hh hh' hODE hder (by nlinarith)
  have h₁ : |x| ≤ 1+x^2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  exact h₁.trans (le_mul_of_one_le_left (by positivity) hR)

/-- The same estimate with a uniform two-sided bound on x. -/
theorem local_generator_error {F : ℝ → ℝ} {x z h R D : ℝ}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hx : |x| ≤ R) (hz : |z| ≤ R)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hODE : deriv (deriv F) x = x * deriv F x + 2)
    (hder : ∀ t ∈ uIcc x (√(1-h^2)*x+h*z), DifferentiableAt ℝ F t ∧
      DifferentiableAt ℝ (deriv F) t ∧ DifferentiableAt ℝ (deriv (deriv F)) t ∧
      |deriv F t| ≤ D ∧ |deriv (deriv F) t| ≤ D ∧ |deriv (deriv (deriv F)) t| ≤ D) :
    |F (√(1-h^2)*x+h*z) - F x - deriv F x * z*h -
      deriv (deriv F) x / 2 * (z^2-1)*h^2 - h^2| ≤ 12*R^3*D*h^3 := by
  have hs := (mul_le_of_le_one_right (abs_nonneg x) hh').trans hx
  simpa only [mul_one] using generator_master hR hD hs hz hh hh' hODE hder
    (C := 1) le_rfl (by simpa only [mul_one] using hx)

end Lacunary
