module

public import NonLocalLib.Application.E6CylinderSpace
public import NonLocalLib.Application.E6CylinderMinimum
public import NonLocalLib.Application.E6Extension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison tests from smooth cylinder approximations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open NonLocalLib.Kernel SignTest
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {h B c : ℝ} {U V : chamber μ Ω hσ}
  {f g r s : E → ℝ}

/-- Equation (7.3), tested only on smooth functions. Here r is the
difference between the nonlinear boundary value and the data. -/
structure Balance (h : ℝ) (U : chamber μ Ω hσ) (r : E → ℝ) : Prop where
  finite : Integrable r ν₀
  eqn : ∀ a : tests Ω, (∫ x, r x * foot a.val x ∂ν₀) = -⟪h • U,embed μ Ω hσ a⟫

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem against (hi : Integrable r ν₀) (a : tests Ω) :
    Integrable (fun x => r x * foot a.val x) ν₀ := by
  have ha : Core Ω a.val := a.property
  obtain ⟨K,hK⟩ := ha.compact.exists_bound_of_continuous ha.smooth.continuous
  exact hi.mul_bdd ha.foot_cont.aestronglyMeasurable
    (Eventually.of_forall fun x => hK (base x))

theorem Balance.sub (hu : Balance h U r) (hv : Balance h V s) :
    Balance h (U-V) (r-s) := by
  refine ⟨hu.finite.sub hv.finite,fun a => ?_⟩
  simp only [Pi.sub_apply,sub_mul,integral_sub (against hu.finite a) (against hv.finite a),
    hu.eqn a,hv.eqn a,smul_sub,inner_sub_left,neg_sub_neg,neg_sub]

theorem Balance.neg (hu : Balance h U r) : Balance h (-U) (-r) := by
  refine ⟨hu.finite.neg,fun a => ?_⟩
  simp only [Pi.neg_apply,neg_mul,integral_neg,hu.eqn a,smul_neg,inner_neg_left]

def cutoff (c : ℝ) (n : ℕ) (x : ℝ) := SignTest.smooth n (x-c)

theorem cutoff_smooth (c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cutoff c n) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem cutoff_zero (hc : 0 ≤ c) (n : ℕ) : cutoff c n 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (sub_nonpos.mpr hc))

theorem cutoff_deriv (c : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, deriv (cutoff c n) x ∈ Icc 0 C := by
  obtain ⟨C,hC,hc⟩ := E6Extension.sign_bound n
  refine ⟨C,hC,fun x => ?_⟩
  have hd := (E6Extension.sign_c1 n).differentiable one_ne_zero (x-c)
  have hs : HasDerivAt (fun z : ℝ => z-c) 1 x := (hasDerivAt_id' x).sub_const _
  change deriv (SignTest.smooth n ∘ (fun z : ℝ => z-c)) x ∈ _
  rw [deriv_comp x hd hs.differentiableAt,hs.deriv,mul_one]
  exact ⟨(increasing n).deriv_nonneg,hc _⟩

def clipped (a : tests Ω) (hc : 0 ≤ c) (n : ℕ) : tests Ω :=
  ⟨cutoff c n ∘ a.val,(show Core Ω a.val from a.property).compose
    (cutoff_smooth c n) (cutoff_zero hc n)⟩

theorem test_pair (a : tests Ω) (hc : 0 ≤ c) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, deriv (cutoff c n) x ∈ Icc 0 C) :
    0 ≤ ⟪embed μ Ω hσ a,embed μ Ω hσ (clipped a hc n)⟫ ∧
    ‖embed μ Ω hσ (clipped a hc n)‖ ≤ C * ‖embed μ Ω hσ a‖ := by
  have ha : Core Ω a.val := a.property
  have hb := ha.compose (cutoff_smooth c n) (cutoff_zero hc n)
  let A := lift μ hσ ha
  let D := lift μ hσ hb
  have he : ∀ᵐ z ∂μ.prod vertical, D z =
      deriv (cutoff c n) (a.val (WithLp.toLp 2 z)) • A z := by
    filter_upwards [lift_ae (μ := μ) hσ ha,lift_ae (μ := μ) hσ hb] with z h₁ h₂
    rw [show D z = _ from h₂,show A z = _ from h₁,ha.field_compose (cutoff_smooth c n)]
  change 0 ≤ ⟪A,D⟫ ∧ ‖D‖ ≤ C * ‖A‖
  constructor
  · rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [he] with z hz
    rw [hz,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (hd _).1 (sq_nonneg _)
  · rw [← Real.norm_of_nonneg hC,← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he,Lp.coeFn_smul C A] with z hz hs
    rw [hz,hs,Pi.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (hd _).1]
    exact mul_le_mul_of_nonneg_right (hd _).2 (norm_nonneg _)

end NonLocalLib.Application.E6Cylinder
