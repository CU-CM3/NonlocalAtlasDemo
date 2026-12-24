module

public import NonLocalLib.Application.P19
public import NonLocalLib.Kernel.TrajectoryCompact

/-!
# P19 · Uniform convergence of vector-valued cohesive motions
-/

public section

open Set Filter Topology NonLocalLib.Kernel.Trajectory

namespace NonLocalLib.Application.P19

variable {d : ℕ} {D : Set (Space d)} {ρ T L : ℝ} {b : ℝ → Field D}
    {η : Set ℝ} {P : η → Field D → ℝ} {u v a g : η → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P19-t5-1@1
/-- Theorem 5.1, PDF p. 16, and (6.29)–(6.30), p. 24.
The mechanical estimate and pointwise spatial compactness yield
a common subsequence converging in the uniform L² topology. Closed
constraints and the initial displacement pass to the limit. The
initial velocity also passes to the right derivative under the
extra condition of a uniform initial modulus for the velocities.
Spatial compactness from Theorem 6.2, the initial energy comparison
and construction of the motions are supplied separately. -/
theorem cohesiveLimit (hρ : 0 < ρ) (hT : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ ε, Motion ρ T b (P ε) (u ε) (v ε) (a ε) (g ε))
    (hu : ∀ ε, u ε 0 = u₀) (hv : ∀ ε, v ε 0 = v₀) (hlefm : ∀ ε, P ε u₀ ≤ L)
    (r : ℕ → η) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (hp : ∀ t ∈ Icc 0 T, IsCompact (closure (range fun n => u (r n) t)))
    {S : Set (Field D)} (hc : IsClosed S) (hs : ∀ ε, ∀ t ∈ Icc 0 T, u ε t ∈ S) :
    ∃ (x : ℝ → Field D) (φ : ℕ → ℕ) (M : ℝ), StrictMono φ ∧ 0 < M ∧
      Tendsto (fun n => (r (φ n) : ℝ)) atTop (𝓝 0) ∧
      ContinuousOn x (Icc 0 T) ∧ TendstoUniformlyOn ((u ∘ r) ∘ φ) x atTop (Icc 0 T) ∧
      x 0 = u₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ S) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖x t - x s‖ ≤ √(2 * M / ρ) * |t - s|) ∧
      ((∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
        ∀ n s, s ∈ Icc 0 T → s < δ → ‖v (r n) s - v₀‖ ≤ c) →
        HasDerivWithinAt x v₀ (Icc 0 T) 0) := by
  obtain ⟨M, hM, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  obtain ⟨x, φ, hφ, hx, ht, hz, hS, hK⟩ := compact_data hρ hT
    (fun n => hm (r n)) (fun n => he (r n)) hp (fun n => hu (r n)) hc (fun n => hs (r n))
  exact ⟨x, φ, M, hφ, hM, hr.comp hφ.tendsto_atTop, hx, ht, hz, hS, hK,
    fun hw => initial_derivative (fun n => hm (r n)) ht hw⟩

#print axioms cohesiveLimit

end NonLocalLib.Application.P19
