module

public import NonLocalLib.Application.P19
public import NonLocalLib.Kernel.TrajectoryWork

/-!
# P19 · Work inequality at the small-horizon limit
-/

public section

open Set Filter Topology MeasureTheory NonLocalLib.Kernel.Trajectory
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P19

variable {d : ℕ} {D : Set (Space d)} {ρ T : ℝ} {b db : ℝ → Field D}
    {η : Set ℝ} {P : η → Field D → ℝ} {u v a g : η → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P19-t5-3@1
/-- Theorem 5.3, (5.11), PDF p. 18 and §6.4. Prove the work
inequality for almost every time.
Identify the velocity as a weak derivative and control its energy by
localized tests. Classical motions, common initial data, the initial
comparison, strong displacement convergence and the spatial lower
inequality along the trajectories are inputs. G denotes a finite
fracture energy on the states in use. Its identification and the
spatial slicing arguments are outside this proof. -/
theorem limitingWork (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ ε, Motion ρ T b (P ε) (u ε) (v ε) (a ε) (g ε))
    (hu : ∀ k, u k 0 = u₀) (hv : ∀ k, v k 0 = v₀) (G : Field D → ℝ)
    (hlefm : ∀ k, P k u₀ ≤ G u₀)
    (x : ℝ → Field D) (r : ℕ → η)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u (r n) t) atTop (𝓝 (x t)))
    (hl : ∀ t ∈ Icc 0 T, ∀ c < G (x t), ∀ᶠ n in atTop, c < P (r n) (u (r n) t)) :
    ∃ z : Path T (Field D),
      (∀ ψ dψ : ℝ → Field D, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪x t, dψ t⟫)) ∧
      ∀ᵐ t ∂time T, G (x t) + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t, x t⟫ ≤
        G u₀ + ρ / 2 * ‖v₀‖ ^ 2 - ⟪b 0, u₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s, x s⟫ := by
  have hc : ContinuousOn b (Icc 0 T) := fun t ht => (hb t ht).continuousWithinAt
  obtain ⟨M, _, he⟩ := uniformEnergy hρ hc hm hu hv hlefm
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Field D) := inferInstance
  obtain ⟨z, φ, hφ, hw, hdt⟩ := derivative_limit hρ hT (fun n => hm (r n))
    (fun n => he (r n)) (fun n => hu (r n)) hx
  refine ⟨z, hdt, ?_⟩
  exact limit_work hρ hb hd (fun n => hm (r (φ n))) (fun n => he (r (φ n)))
    (fun n => hu _) (fun n => hv _) (fun n => hlefm _)
    (fun t ht => (hx t ht).comp hφ.tendsto_atTop) G
    (fun t ht c h => hφ.tendsto_atTop.eventually (hl t ht c h)) hw

#print axioms limitingWork

end NonLocalLib.Application.P19
