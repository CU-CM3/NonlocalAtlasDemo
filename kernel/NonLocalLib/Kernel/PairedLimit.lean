module

public import NonLocalLib.Kernel.PairedBalance
public import NonLocalLib.Kernel.TrajectoryWork

/-!
# Second-order weak balance from displacement convergence

The time argument keeps an arbitrary spatial pairing and its normalization.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

variable {x₀ : H} {ψ dψ d₂ψ : ℝ → H}

theorem pairedLimit (hρ : 0 < ρ) (ht : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T))
    (he : ∀ n, ∀ r ∈ Icc 0 T, total ρ (p n) (x n) (w n) r ≤ C)
    (h₀ : ∀ n, x n 0 = x₀)
    (hx : ∀ s ∈ Icc 0 T, Tendsto (fun n => x n s) atTop (𝓝 (u s)))
    (hd : ContinuousOn d₂ψ (Icc 0 T))
    (hf : ∀ r ∈ Icc 0 T, HasDerivWithinAt ψ (dψ r) (Icc 0 T) r)
    (hg : ∀ r ∈ Icc 0 T, HasDerivWithinAt dψ (d₂ψ r) (Icc 0 T) r)
    (e₀ : ψ 0 = 0) (e₁ : ψ T = 0) (j₀ : dψ 0 = 0) (j₁ : dψ T = 0)
    {κ M : ℝ} {G : ℝ → ℝ}
    (bound : ∀ n, ∀ r ∈ Icc 0 T, |⟪g n r,ψ r⟫| ≤ M)
    (lim : ∀ᵐ r ∂time T, Tendsto (fun n => ⟪g n r,ψ r⟫) atTop (𝓝 (κ * G r))) :
    ρ * (∫ t in Icc 0 T, ⟪u t,d₂ψ t⟫) + κ * (∫ t in Icc 0 T, G t) =
      ∫ t in Icc 0 T, ⟪b t,ψ t⟫ := by
  have cf : ContinuousOn ψ (Icc 0 T) := fun r hr => (hf r hr).continuousWithinAt
  have force (n : ℕ) : ContinuousOn (g n) (Icc 0 T) := by
    refine (hb.sub (continuousOn_const.smul (ha n)) :
      ContinuousOn (fun t => b t - ρ • a n t) (Icc 0 T)).congr ?_
    exact fun t h => eq_sub_of_add_eq ((hm n).equation t h)
  have H : Tendsto (fun n => ∫ t in Icc 0 T, ⟪g n t,ψ t⟫)
      atTop (𝓝 (∫ t in Icc 0 T, κ * G t)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_
      (integrable_const M) ?_ lim
    · exact fun n => ((force n).inner cf).aestronglyMeasurable_of_isCompact isCompact_Icc
        measurableSet_Icc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      rw [Real.norm_eq_abs]
      exact bound n t h
  rw [integral_const_mul] at H
  have V := work_integral_limit hρ hd hm he h₀ hx (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)
  simp only [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc] at V
  have U : Tendsto (fun n => ∫ t in Icc (0:ℝ) T, ⟪x n t, d₂ψ t⟫) atTop
      (𝓝 (∫ t in Icc (0:ℝ) T, ⟪u t, d₂ψ t⟫)) := by
    simpa only [real_inner_comm (d₂ψ _) _] using V
  exact tendsto_nhds_unique_of_eventuallyEq ((U.const_mul ρ).add H) tendsto_const_nhds
    (Eventually.of_forall fun n => pairedBalance ht hb (hm n) ((force n).inner cf) hd hf hg
      e₀ e₁ j₀ j₁)

#print axioms pairedLimit
end NonLocalLib.Kernel.Trajectory
