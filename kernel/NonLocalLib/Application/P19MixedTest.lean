module

public import NonLocalLib.Application.P19MotionConvergence
public import NonLocalLib.Kernel.PairedLimit

@[expose] public section
noncomputable section
open NonLocalLib.Kernel.Trajectory
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal

namespace NonLocalLib.Application.P19.Steps

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}
    {ρ T K C κ : ℝ} {p : Law} {l : ℝ≥0}
    {b u ψ dψ d₂ψ : ℝ → Field D} {x w a g : ℕ → ℝ → Field D} {x₀ : Field D}

-- claim: P19-t5-4@2
/-- (6.54) to (6.58), with a general time-dependent spatial test.
Control the force using the full directional energy and a uniform
Lipschitz test bound. Preserve the scalar from the spatial limit. This
does not infer a value for that scalar or identify the elasticity tensor. -/
theorem mixedTest (J : Setting D σ p K) (hρ : 0 < ρ) (ht : 0 ≤ T)
    (hb : ContinuousOn b (Icc 0 T))
    (m : ∀ n, Motion ρ T b (fullEnergy σ p (step n)) (x n) (w n) (a n) (g n))
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T))
    (he : ∀ n, ∀ r ∈ Icc 0 T, total ρ (fullEnergy σ p (step n)) (x n) (w n) r ≤ C)
    (h₀ : ∀ n, x n 0 = x₀)
    (hx : ∀ r ∈ Icc 0 T, Tendsto (fun n => x n r) atTop (𝓝 (u r)))
    (hd : ContinuousOn d₂ψ (Icc 0 T))
    (hf : ∀ r ∈ Icc 0 T, HasDerivWithinAt ψ (dψ r) (Icc 0 T) r)
    (hg : ∀ r ∈ Icc 0 T, HasDerivWithinAt dψ (d₂ψ r) (Icc 0 T) r)
    (e₀ : ψ 0 = 0) (e₁ : ψ T = 0) (j₀ : dψ 0 = 0) (j₁ : dψ T = 0)
    (test : ∀ t ∈ Icc 0 T, Test σ (ψ t) l)
    (G : ℝ → ℝ)
    (lim : ∀ᵐ r ∂time T, Tendsto (fun n => ⟪g n r,ψ r⟫) atTop (𝓝 (κ * G r))) :
    ρ * (∫ t in Icc 0 T, ⟪u t,d₂ψ t⟫) + κ * (∫ t in Icc 0 T, G t) =
      ∫ t in Icc 0 T, ⟪b t,ψ t⟫ := by
  apply pairedLimit (M := C + 2*K*((l:ℝ)^2 * (2 * ∫ z, supported D z ∂σ))) hρ ht hb
    m ha he h₀ hx hd hf hg e₀ e₁ j₀ j₁ _ lim
  intro n s h
  have bound : fullEnergy σ p (step n) (x n s) ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n s h)
  exact test_force J.average J.kp J.tangent (test s h) J.domain
    (step_pos n) (J.finite _ (step_pos n)) (J.meas _ (step_pos n) _) (x n s) (g n s)
    bound ((m n).gradient s h)

#print axioms mixedTest
end NonLocalLib.Application.P19.Steps
