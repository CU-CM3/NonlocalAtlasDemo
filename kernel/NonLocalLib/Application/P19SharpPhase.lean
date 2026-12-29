module
public import NonLocalLib.Application.P19PhaseStructure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Sharp-interface compactness from the physical energy and its dissipation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {X V : ℕ → ℝ → SliceField U ℝ} {Y L dL : ℝ → SliceField U ℝ}
    {δ l : ℕ → ℝ} {s : ∀ n t, State U (X n t)} {σ : ℕ → ℕ}

/-- Auxiliary energy estimate for (7.12)–(7.13) with the initial kinetic bound stated
explicitly. The derivation uses the integrated law without differentiating
in time. Both spatial compactness and the limiting SBV structure follow
from (7.4)–(7.6), without an assumed Gamma-convergence inequality. -/
theorem phase_limit (hU : IsOpen U) (hμ : 0 < μ) (hγ : 0 < γ)
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (dL t) (Icc 0 T) t)
    (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, Balance (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (hk : ∀ n, ‖V n 0‖^2/2 ≤ C) (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ (y : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (D : ℝ), StrictMono φ ∧
      ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, griffithSlice U (y t) μ γ D := by
  have hc : ContinuousOn L (Icc 0 T) := fun t ht' => (hL t ht').continuousWithinAt
  obtain ⟨Y,φ,hφ,hc',hy⟩ := common_subsequence hU hμ hγ hp ht hb hT hr hc hd he hi hk hM hx
  obtain ⟨D,hD⟩ := phase_structure hU hμ hγ hp ht hb hT hr hc hd he hi hk hM hx hφ hy
  exact ⟨Y,φ,D,hφ,hc',hy,hD⟩

/-- In the fixed-initial-velocity convention of (7.8), the kinetic
bound follows from the data, even with varying initial phase fields. -/
theorem phase_fixed_velocity (hU : IsOpen U) (hμ : 0 < μ) (hγ : 0 < γ)
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (dL t) (Icc 0 T) t)
    (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, Balance (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (u₁ : SliceField U ℝ) (hk : ∀ n, V n 0 = u₁) (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ (y : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (D : ℝ), StrictMono φ ∧
      ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ φ) y atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, griffithSlice U (y t) μ γ D := by
  exact phase_limit hU hμ hγ hp ht hb hT hr hL hd he hi
    (C := ‖u₁‖^2/2) (fun n => by rw [hk n]) hM hx

#print axioms phase_limit
#print axioms phase_fixed_velocity

end NonLocalLib.Application.P19.Phase
