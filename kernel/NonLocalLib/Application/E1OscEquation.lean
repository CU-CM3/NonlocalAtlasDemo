module

public import NonLocalLib.Application.E1OscKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Normalized local equation, sign reversal and constants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

def Elliptic (μ : Measure E) (a L : ℝ) (K : E → E → ℝ) : Prop :=
  ∀ᵐ z : E × E ∂μ.prod μ, shell a z.1 z.2 ≤ K z.1 z.2 ∧
    K z.1 z.2 ≤ L * shell a z.1 z.2

def Remote (μ : Measure E) (p a : ℝ) (u : E → ℝ) :=
  ∀ o : E, ∀ r : ℝ, 0 < r → Integrable (far p a u o) (μ.restrict (ball o r)ᶜ)

structure Solution (μ : Measure E) (Ω : Set E) (p a L : ℝ) (K : E → E → ℝ)
    (f u : E → ℝ) : Prop where
  contrast : 1 ≤ L
  elliptic : Elliptic μ a L K
  meas : Measurable f
  measurable : Measurable u
  inside : ∀ o : E, ∀ r : ℝ, ball o r ⊆ Ω → Space (μ.restrict (ball o r)) p a u
  tail : Remote μ p a u
  weak : ∀ η, Space μ p a η → HasCompactSupport η → tsupport η ⊆ Ω →
    (∀ x, 0 ≤ η x) →
    Integrable (test K (gradient p u) η) (μ.prod μ) ∧
    (∫ z, test K (gradient p u) η z ∂μ.prod μ) = ∫ x, f x * η x ∂μ

omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Solution.neg (hu : Solution μ Ω p a L K₀ f u) :
    Solution μ Ω p a L K₀ (fun x => -f x) (fun x => -u x) := by
  refine ⟨hu.contrast,hu.elliptic,hu.meas.neg,hu.measurable.neg,
    fun o r hi => space_neg (hu.inside o r hi),?_,?_⟩
  · intro o r hr
    have h : far p a (fun x => -u x) o = far p a u o := by funext y; simp only [far,abs_neg]
    rw [h];exact hu.tail o r hr
  intro η hη hc hi hn
  obtain ⟨h₁,he⟩ := hu.weak η hη hc hi hn
  have h : test K₀ (gradient p (fun x => -u x)) η = -test K₀ (gradient p u) η := by
    ext1 z
    simp only [Pi.neg_apply,test,gradient,flux,neg_sub_neg]
    ring
  rw [h,Pi.neg_def,integral_neg,he]
  refine ⟨h₁.neg,?_⟩
  simp_rw [neg_mul,integral_neg]

theorem Remote.shift (hu : Remote μ p (dim E+σ) u) (hm : Measurable u)
    (hp : 1 < p) (hgain : Integrable (gain p (dim E+σ)) μ) (c : ℝ) :
    Remote μ p (dim E+σ) (fun x => u x-c) := by
  intro o r hr
  have h₀ := (shell_estimate hr hgain o).1
  have h₁ := ((hu o r hr).add (h₀.mul_const (|c|^(p-1)))).const_mul ((2:ℝ)^(p-1))
  refine h₁.mono_nonneg (show Measurable (far p (dim E+σ) (fun x => u x-c) o) by
    unfold far radial;fun_prop).aestronglyMeasurable (Eventually.of_forall (far_nn _ _ _ _)) ?_
  filter_upwards with y
  have h := (rpow_le_rpow (abs_nonneg _) (abs_sub (u y) c) (sub_nonneg.mpr hp.le)).trans
    (sum_power (sub_nonneg.mpr hp.le) (abs_nonneg _) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left h (rad_nn (dim E+σ) (o-y))).trans_eq ?_
  simp only [Pi.add_apply,far,shell]
  ring

theorem Solution.shift (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hp : 1 < p)
    (hgain : Integrable (gain p (dim E+σ)) μ) (c : ℝ) :
    Solution μ Ω p (dim E+σ) L K₀ f (fun x => u x-c) := by
  refine ⟨hu.contrast,hu.elliptic,hu.meas,hu.measurable.sub measurable_const,?_,
    hu.tail.shift hu.measurable hp hgain c,?_⟩
  · intro o r hi
    let _ := finite_ball μ o r
    exact shift_space (hu.inside o r hi) (zero_lt_one.trans hp) c
  intro η hη hc hi hn
  have h : gradient p (fun x => u x-c) = gradient p u := by
    funext x y; simp only [gradient,flux,sub_sub_sub_cancel_right]
  rw [h]; exact hu.weak η hη hc hi hn

end NonLocalLib.Application.E1.Osc
