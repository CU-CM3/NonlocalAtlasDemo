module

public import NonLocalLib.Application.T2Iteration
public import NonLocalLib.Application.T2FixedHorizon
public import NonLocalLib.Application.T2SmallHorizon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# T2 · The same upwind rule has both time-uniform limits

Finite-rate linear specialization of Theorem 4.3. The grid is
represented by an L¹ reconstruction translated by whole cell
widths. The initial projection error is left explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open Set MeasureTheory NonLocalLib.Kernel.LinearEvolution

def Accurate (u : X) (T ε : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ] {δ : ℝ}
    (M : Stencil μ δ) (F : ℝ → X →L[ℝ] X) :=
  ∀ w, ‖w-u‖ ≤ ε/8 → ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 T →
    k*M.dt ≤ t ∧ t ≤ (k+1:ℝ)*M.dt → ‖M.step^[k] w - F t u‖ < ε

-- claim: T2-result-5@2
/-- Theorem 4.3, linear upwind case. Both limits use the same Euler rule
in the L¹ reconstruction. The approximating initial field may be any
reconstruction with the stated initial error, and the fixed-horizon
rate has finite total mass. No uniform bound on the family is needed
for the second assertion. -/
theorem two_limits (u : X) (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (he : 0 < ε) :
    (∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ], ∀ δ : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ M : Stencil μ δ, M.dx ≤ r → M.dt ≤ r →
        Accurate u T ε M (prop (generator μ))) ∧
    (∃ r : ℝ, 0 < r ∧ ∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ], ∀ δ : ℝ,
      ∀ M : Stencil μ δ, δ ≤ r → M.dx ≤ r → M.dt ≤ r →
        Accurate u T ε M localFlow) := by
  have e : 0 < ε/8 := by positivity
  obtain ⟨v,d,hv,near⟩ := tangent_dense u e
  let B := ε/(4*(1+T))
  have pos : 0 < B := by unfold B; positivity
  have hB : B * (4*(1+T)) = ε := div_mul_cancel₀ _ (by positivity)
  constructor
  · intro μ _ δ
    have F := nonlocal_flow μ
    obtain ⟨r,hr,b⟩ := Stencil.fixed_step μ δ hv pos
    obtain ⟨s,hs,z⟩ := F.initial_time v e
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro M hx ht
    apply F.window M pos hB v near (b M (le_min_iff.mp hx).1 (le_min_iff.mp ht).1)
    exact fun t h => z t ⟨h.1,h.2.trans (le_min_iff.mp ht).2⟩
  · obtain ⟨r,hr,b⟩ := Stencil.small_step hv pos
    obtain ⟨s,hs,z⟩ := translation_flow.initial_time v e
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro μ _ δ M hδ hx ht
    apply translation_flow.window M pos hB v near
      (b μ δ M (le_min_iff.mp hδ).1 (le_min_iff.mp hx).1 (le_min_iff.mp ht).1)
    exact fun t h => z t ⟨h.1,h.2.trans (le_min_iff.mp ht).2⟩

#print axioms two_limits
end NonLocalLib.Application.T2.Upwind
