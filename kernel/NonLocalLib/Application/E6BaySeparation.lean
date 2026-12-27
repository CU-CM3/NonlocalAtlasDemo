module

public import NonLocalLib.Application.E6ChamberResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated spatial tests for an evolution with bounded initial data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

variable {q : ℝ≥0 → bounded ν} {W : Curve H} {b : ℝ}

omit [IsFiniteMeasure ν] in
theorem time_product {η : ℝ → ℝ} (ht : Distribution.TimeTest a b η) (P : H) :
    HasCompactSupport (fun t => η t • P) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
  intro t h
  by_contra hx
  exact h (by change η t • P = 0; rw [ht.2 t (fun hy => hx (Ioo_subset_Icc_self hy)),zero_smul])

theorem separated (he : Equation T c q W) (P : H)
    (η : ℝ → ℝ) (ht : Distribution.TimeTest a b η) :
    (∫ t in Ioc a b, ⟪data (q t.toNNReal),T P⟫ * deriv η t) =
      ∫ t in Ioc a b, (c * ⟪W t,P⟫) * η t := by
  have hq := he (fun t => η t • P) (fun t => η t • T P) (fun t => deriv η t • T P)
    ((ht.1.continuous.smul continuous_const).memLp_of_hasCompactSupport (time_product ht _))
    (fun _ => map_smul _ _ _) (time_product ht _)
    (fun t => ((ht.1.differentiable one_ne_zero) t).hasDerivAt.smul_const _)
    ((ht.1.continuous_deriv le_rfl).smul continuous_const)
  simp only [real_inner_smul_right,← integral_const_mul] at hq
  have hz (t : ℝ) (hx : t ∉ Icc a b) : deriv η t = 0 := by
    have hv : η =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact ht.2 _ (fun h => hy (Ioo_subset_Icc_self h))
    rw [hv.deriv_eq,deriv_const']
  rw [← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t h => mul_eq_zero_of_right _ (hz t h)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t h => mul_eq_zero_of_right _ (ht.2 t (fun hx => h (Ioo_subset_Icc_self hx))))]
  refine Eq.trans ?_ (hq.trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
