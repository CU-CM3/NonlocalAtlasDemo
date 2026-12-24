module

public import NonLocalLib.Application.P18
public import NonLocalLib.Kernel.TrajectoryCompact

/-!
# P18 · Compactness of scalar trajectories and the lower energy estimate
-/

public section

open Set Filter Topology NonLocalLib.Kernel.Trajectory
open scoped ENNReal

namespace NonLocalLib.Application.P18

variable {D : Set Plane} {ρ T L : ℝ} {b : ℝ → Field D}
    {P : ℝ → Field D → ℝ} {u v a g : ℕ → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P18-t3-1@1
/-- Theorem 3.1, PDF p. 12 and (4.16)–(4.18), pp. 17–18.
Derive the common mechanical bound, extract a single subsequence
converging uniformly in time in planar L², and bound the extended
fracture energy of the limit at every time. The initial comparison,
spatial compactness at fixed time, and the sequential lower bound
for the fracture energy are inputs. The closed state constraint can
encode zero exterior displacement. No proof of the spatial SBV
compactness, jump geometry or material constants is included. -/
theorem fractureLimit (hρ : 0 < ρ) (hT : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ k, Motion ρ T b (P (horizon k)) (u k) (v k) (a k) (g k))
    (hu : ∀ k, u k 0 = u₀) (hv : ∀ k, v k 0 = v₀)
    (hlefm : ∀ k, P (horizon k) u₀ ≤ L)
    (hp : ∀ t ∈ Icc 0 T, IsCompact (closure (range fun i => u i t)))
    {S : Set (Field D)} (hc : IsClosed S) (hs : ∀ k, ∀ t ∈ Icc 0 T, u k t ∈ S)
    (G : Field D → ℝ≥0∞)
    (hl : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (z : ℕ → Field D) (y : Field D),
      Tendsto z atTop (𝓝 y) →
        G y ≤ liminf (fun n => ENNReal.ofReal (P (horizon (σ n)) (z n))) atTop) :
    ∃ (x : ℝ → Field D) (φ : ℕ → ℕ) (M : ℝ), StrictMono φ ∧ 0 < M ∧
      ContinuousOn x (Icc 0 T) ∧ TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) ∧
      x 0 = u₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ S ∧ G (x t) ≤ ENNReal.ofReal M) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖x t - x s‖ ≤ √(2 * M / ρ) * |t - s| := by
  obtain ⟨M, hM, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  obtain ⟨x, φ, hφ, hx, ht, hz, hS, hK⟩ := compact_data hρ hT hm he hp hu hc hs
  exact ⟨x, φ, M, hφ, hM, hx, ht, hz, fun t h =>
    ⟨hS t h, potential_bound hρ he hφ ht hl h⟩, hK⟩

#print axioms fractureLimit

end NonLocalLib.Application.P18
