module

public import NonLocalLib.Application.P10ContinueFormula
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong reconstruction of the scalar evolution, P10 Theorem 3.3
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
open NonLocalLib.Kernel.LinearEvolution

theorem smooth_response {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) (x : V) :
    ContDiff ℝ 1 (response A 0 x) := by
  have h : ∀ t, HasDerivAt (response A 0 x) (A (response A 0 x t)) t := by
    intro t
    simpa using response_deriv A (b := 0) continuous_const x t
  have hm : Differentiable ℝ (response A 0 x) := fun t => (h t).differentiableAt
  exact contDiff_one_iff_deriv.mpr ⟨hm,
    (show deriv (response A 0 x) = A ∘ response A 0 x from funext fun x => (h x).deriv).symm ▸
      (A.continuous.comp hm.continuous)⟩

namespace Coeff
variable {Ω : Set X} {B C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (m.restrict Ω)] (D : Coeff (m.restrict Ω) Y C B)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞)

local notation "μ" => m.restrict Ω
local notation "U" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

variable {T : ℝ}

def limitSolution (u₀ : U) : ℝ → U := response (D.effective ν hp) 0 u₀

-- claim: P10-t3-3@1
/-- Theorem 3.3, including (3.7). The kernel in (3.3) uses
K(x,t) = ρ(t−x), with both bounds supplied by density_bound.
The cell is the standard torus with Haar probability. Every initial
field in Lᵖ(Ω;C(Y)) is allowed. The microscopic solution may be any
solution of the indicated initial value problem. -/
theorem reconstruction (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0)
    (hε : Tendsto ε atTop (𝓝 0)) (u₀ : U) :
    ContDiff ℝ 1 (D.limitSolution ν hp u₀) ∧
    Solves (D.effective ν hp) 0 u₀ T (D.limitSolution ν hp u₀) ∧
    (∀ v, Solves (D.effective ν hp) 0 u₀ T v →
      EqOn v (D.limitSolution ν hp u₀) (Icc 0 T)) ∧
    ∀ w : ℕ → ℝ → V, (∀ n, Solves (D.atScale P hp (ε n)) 0
        (reconstruct μ P (ε n) u₀) T (w n)) →
      ∀ t ∈ Icc 0 T, Tendsto (fun n =>
        ‖w n t - reconstruct μ P (ε n) (D.limitSolution ν hp u₀ t)‖) atTop (𝓝 0) := by
  have hh : Solves (D.effective ν hp) 0 u₀ T (D.limitSolution ν hp u₀) :=
    response_solves _ continuousOn_const _
  refine ⟨smooth_response _ _,hh,
    fun _ h => h.eq_response continuousOn_const,fun w hw t ht => ?_⟩
  exact NonLocalLib.Application.P10Reconstruction.firstReconstruction
    (A := fun n => D.atScale P hp (ε n)) (R := fun n => reconstruct μ P (ε n))
    (fun n => D.op_bound P hp (ε n)) (fun n => reconstruct_norm μ P (ε n))
    (D.defect ν P hp hΩ he hε) hh (fun n => by
      simp only [Function.comp_def, Pi.zero_apply, map_zero]
      exact hw n) ht

#print axioms reconstruction

end Coeff

end NonLocalLib.Application.P10.Periodic
