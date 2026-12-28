module

public import NonLocalLib.Kernel.TestedVelocity
public import NonLocalLib.Kernel.TrajectoryWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A time representative with pointwise kinetic lower bounds
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

variable {z : ℝ → H} {x₀ : H}

theorem weakKineticLower {v : H} {V : ℕ → H}
    (h : ∀ y : H, Tendsto (fun n => ⟪V n,y⟫) atTop (𝓝 ⟪v,y⟫)) :
    ∀ c < ‖v‖ ^ 2, ∀ᶠ n in atTop, c < ‖V n‖ ^ 2 := by
  intro c hc
  have e := h v
  rw [real_inner_self_eq_norm_sq] at e
  filter_upwards [e.eventually (lt_mem_nhds (show (c + ‖v‖^2) / 2 < ‖v‖^2 by linarith))] with n hn
  change (c + ‖v‖^2) / 2 < ⟪V n,v⟫ at hn
  nlinarith [real_inner_le_norm (V n) v, sq_nonneg (‖V n‖ - ‖v‖)]

/-- The distribution identity for time-dependent tests, using the same
pointwise representative as in the kinetic lower bound. -/
theorem pointwiseParts (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (he : ∀ n, ∀ r ∈ Icc 0 T, total ρ (p n) (x n) (w n) r ≤ C)
    (h₀ : ∀ n, x n 0 = x₀)
    (hx : ∀ s ∈ Icc 0 T, Tendsto (fun n => x n s) atTop (𝓝 (u s)))
    (hw : ∀ r ∈ Icc 0 T, ∀ q : H, Tendsto (fun n => ⟪w n r,q⟫) atTop (𝓝 ⟪z r,q⟫))
    (ψ dψ : ℝ → H) (hd : ContinuousOn dψ (Icc 0 T))
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t)
    (hz₀ : ψ 0 = 0) (hz₁ : ψ T = 0) :
    (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫) := by
  have hc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousWithinAt
  let K := Real.sqrt (2*C/ρ)
  have hi : Tendsto (fun n => ∫ t in Icc (0:ℝ) T, ⟪w n t, ψ t⟫) atTop
      (𝓝 (∫ t in Icc (0:ℝ) T, ⟪z t, ψ t⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => K * ‖ψ t‖) ?_
      (hc.norm.integrableOn_Icc.const_mul _) ?_ ?_
    · intro n
      exact ((motion_continuous (hm n)).2.inner hc).aestronglyMeasurable_of_isCompact
        isCompact_Icc measurableSet_Icc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hρ]
      have hn := he n t h
      unfold total at hn
      linarith [(hm n).nonneg t h]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      exact hw t h _
  have hu := work_integral_limit hρ hd hm he h₀ hx (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
  simp only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hu
  have hv : Tendsto (fun n => ∫ t in Icc (0:ℝ) T, ⟪x n t, dψ t⟫) atTop
      (𝓝 (∫ t in Icc (0:ℝ) T, ⟪u t, dψ t⟫)) := by
    simpa only [real_inner_comm (dψ _) _] using hu
  exact tendsto_nhds_unique_of_eventuallyEq hi hv.neg
    (Eventually.of_forall fun n => time_parts hT (hm n) hd hψ hz₀ hz₁)

#print axioms weakKineticLower
#print axioms pointwiseParts
end NonLocalLib.Kernel.Trajectory
