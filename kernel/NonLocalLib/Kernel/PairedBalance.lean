module

public import NonLocalLib.Kernel.TrajectoryWeak
import Mathlib.Tactic.Linarith

/-!
# Testing a second-order evolution with space-time fields

The two endpoint terms vanish for fields flat at the endpoints. The test
does not have to be a product of a spatial and a temporal factor.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

variable {P : H → ℝ} {v y q ψ dψ d₂ψ : ℝ → H}

theorem pairedBalance (ht : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (h : Motion ρ T b P u v y q)
    (hc : ContinuousOn (fun t => ⟪q t,ψ t⟫) (Icc 0 T))
    (hd : ContinuousOn d₂ψ (Icc 0 T))
    (hf : ∀ r ∈ Icc 0 T, HasDerivWithinAt ψ (dψ r) (Icc 0 T) r)
    (hg : ∀ r ∈ Icc 0 T, HasDerivWithinAt dψ (d₂ψ r) (Icc 0 T) r)
    (h₀ : ψ 0 = 0) (h₁ : ψ T = 0) (j₀ : dψ 0 = 0) (j₁ : dψ T = 0) :
    ρ * (∫ t in Icc 0 T, ⟪u t,d₂ψ t⟫) + (∫ t in Icc 0 T, ⟪q t,ψ t⟫) =
      ∫ t in Icc 0 T, ⟪b t,ψ t⟫ := by
  obtain ⟨_,cv⟩ := motion_continuous h
  have cf : ContinuousOn ψ (Icc 0 T) := fun r hr => (hf r hr).continuousWithinAt
  have cg : ContinuousOn dψ (Icc 0 T) := fun r hr => (hg r hr).continuousWithinAt
  have e (t : ℝ) (m : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => ρ * ⟪v r,ψ r⟫)
        (ρ * ⟪v t,dψ t⟫ + (⟪b t,ψ t⟫ - ⟪q t,ψ t⟫)) (Icc 0 T) t := by
    rw [← h.equation t m,inner_add_left,real_inner_smul_left,add_sub_cancel_left,← mul_add]
    exact ((h.acceleration t m).inner ℝ (hf t m)).const_mul ρ
  have i : (∫ t in (0 : ℝ)..T, ρ * ⟪v t,dψ t⟫ + (⟪b t,ψ t⟫ - ⟪q t,ψ t⟫)) =
      ρ * ⟪v T,ψ T⟫ - ρ * ⟪v 0,ψ 0⟫ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (continuousOn_const.mul (cv.inner cf))
    · exact fun t m => (e t (Ioo_subset_Icc_self m)).hasDerivAt (Icc_mem_nhds m.1 m.2)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact (continuousOn_const.mul (cv.inner cg)).add ((hb.inner cf).sub hc)
  have mv : ContinuousOn (fun t => ρ * ⟪v t,dψ t⟫) (Icc 0 T) :=
    continuousOn_const.mul (cv.inner cg)
  have mb : ContinuousOn (fun t => ⟪b t,ψ t⟫ - ⟪q t,ψ t⟫) (Icc 0 T) := (hb.inner cf).sub hc
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_add mv.integrableOn_Icc mb.integrableOn_Icc,
    integral_sub (hb.inner cf).integrableOn_Icc hc.integrableOn_Icc,
    integral_const_mul,time_parts ht h hd hg j₀ j₁,
    h₀,h₁,inner_zero_right,inner_zero_right] at i
  linarith

#print axioms pairedBalance
end NonLocalLib.Kernel.Trajectory
