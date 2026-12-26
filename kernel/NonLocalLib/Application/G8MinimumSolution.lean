module

public import NonLocalLib.Application.G8MinimumInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimization under the actual label constraints
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

variable [Nontrivial E] [μ.IsAddHaarMeasure] {z : E}

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → E}

def cost (x : W.graph) := ‖x.val.2‖^2 / 2

theorem attained (D : Region Ω) (Z : ∀ i, W.Site (p i)) (h : W.collar p) (b : ι → ℝ) :
    ∃! x : W.graph, (∀ i, W.evaluate (Z i) x = b i) ∧
      ∀ y : W.graph, (∀ i, W.evaluate (Z i) y = b i) → W.cost x ≤ W.cost y := by
  classical
  let A : Set W.graph := {x | ∀ i, W.evaluate (Z i) x = b i}
  let _ : CompleteSpace W.graph := W.closed.completeSpace_coe
  let P : W.graph →L[ℝ] 𝓕 :=
    (ContinuousLinearMap.snd ℝ 𝓥 𝓕).comp W.graph.subtypeL
  have hA : A.Nonempty := W.interpolate D Z h b
  have hC : IsClosed A := by
    rw [show A = ⋂ i, {x | W.evaluate (Z i) x = b i} by ext; simp [A]]
    exact isClosed_iInter fun i => isClosed_eq (W.evaluate (Z i)).continuous continuous_const
  have hV : Convex ℝ A := by
    intro x hx y hy c d _ _ he i
    rw [map_add,map_smul,map_smul,hx i,hy i,←add_smul,he,one_smul]
  let i : ι := Classical.arbitrary ι
  obtain ⟨K,_,HK⟩ := W.anchored_bound D (Z i)
  have H (x) (hx : x ∈ A) (y) (hy : y ∈ A) : ‖x-y‖ ≤ K * ‖P x-P y‖ :=
    HK (x-y) (by rw [map_sub,hx i,hy i,sub_self])
  exact minimize hA hC hV H

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem cost_formula (x : W.graph) :
    W.cost x = (∫ t in Ω, W.w t ^ 2 * ‖W.gradient x.val.2 t‖^2 ∂μ) / 2 := by
  unfold cost
  rw [← W.graph_energy]
  rfl

end Scale

end NonLocalLib.Application.G8.Balls.Variational
