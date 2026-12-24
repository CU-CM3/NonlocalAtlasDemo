module

public import NonLocalLib.Application.P18
public import NonLocalLib.Kernel.TrajectoryWeak

/-!
# P18 · Weak time derivative of the antiplane limit
-/

public section

open Set Filter Topology MeasureTheory NonLocalLib.Kernel.Trajectory
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P18

variable {D : Set Plane} {ρ T L : ℝ} {b : ℝ → Field D}
    {P : ℝ → Field D → ℝ} {u v a g : ℕ → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P18-t4-3@1
/-- Theorem 4.3, (4.19), PDF p. 18. Extract a weakly convergent
subsequence of the velocities in L² in time with scalar spatial L²
values. Identify the limit by testing against all C¹ paths with
zero endpoint values. This uses the mechanical bound for given
classical motions and the initial energy comparison. Strong
convergence of displacements at every time is assumed. No fixed-time
weak convergence of the velocities or initial trace is inferred. -/
theorem weakVelocity (hρ : 0 < ρ) (hT : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ k, Motion ρ T b (P (horizon k)) (u k) (v k) (a k) (g k))
    (hu : ∀ k, u k 0 = u₀) (hv : ∀ k, v k 0 = v₀)
    (hlefm : ∀ k, P (horizon k) u₀ ≤ L)
    (r : ℕ → ℕ) (hr : StrictMono r)
    (x : ℝ → Field D) (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u (r n) t) atTop (𝓝 (x t))) :
    ∃ (z : Path T (Field D)) (φ : ℕ → ℕ), StrictMono φ ∧
      StrictMono (r ∘ φ) ∧
      (∀ f : Path T (Field D),
        Tendsto (fun n => ∫ t in Icc (0 : ℝ) T, ⟪v (r (φ n)) t, f t⟫)
          atTop (𝓝 (∫ t in Icc (0 : ℝ) T, ⟪z t, f t⟫))) ∧
      ∀ ψ dψ : ℝ → Field D, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪x t, dψ t⟫) := by
  obtain ⟨M, _, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Field D) := inferInstance
  obtain ⟨z, φ, hφ, hw, hd⟩ := derivative_limit hρ hT (fun n => hm (r n))
    (fun n => he (r n)) (fun n => hu (r n)) hx
  refine ⟨z, φ, hφ, hr.comp hφ, ?_, hd⟩
  intro f
  have hf := hw f
  rw [L2.inner_def z f] at hf
  refine hf.congr' (Eventually.of_forall fun n => ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  unfold sample
  filter_upwards [(path_mem (motion_continuous (hm (r (φ n)))).2).coeFn_toLp] with t ht
  rw [ht]

#print axioms weakVelocity

end NonLocalLib.Application.P18
