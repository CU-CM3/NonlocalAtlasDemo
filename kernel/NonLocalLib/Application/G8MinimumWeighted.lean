module

public import NonLocalLib.Application.G8MinimumScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed linear graph of the properly weighted gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

def graph : Submodule ℝ (𝓥 × 𝓕) :=
  (hPairs m).comap ((LinearMap.fst ℝ 𝓥 𝓕).prod
    (W.gradient.toLinearMap.comp (LinearMap.snd ℝ 𝓥 𝓕)))

theorem closed : IsClosed (W.graph : Set (𝓥 × 𝓕)) := by
  have hc : IsClosed (hPairs m : Set (𝓥 × 𝓓)) := isClosed_closure
  exact hc.preimage (continuous_fst.prodMk (W.gradient.continuous.comp continuous_snd))

theorem weighted {v : 𝓥} {g : 𝓕} (h : (v,g) ∈ W.graph) : Weighted μ Ω W.γ v (W.gradient g) := by
  have H : (v,W.gradient g) ∈ hPairs m := h
  exact ⟨graph_h1 H,Eventually.of_forall fun _ => sq_nonneg _,
    (Lp.memLp g).norm.integrable_sq.congr ((W.formula g).mono fun _ h => h.symm)⟩

theorem norm_eq (v : 𝓥) (g : 𝓕) :
    normH μ Ω W.γ v (W.gradient g) = Real.sqrt (‖v‖^2+‖g‖^2) := by
  rw [normH,size,← sq_real,W.graph_energy,Real.sq_sqrt (sq_nonneg _)]

end Scale

end NonLocalLib.Application.G8.Balls.Variational
