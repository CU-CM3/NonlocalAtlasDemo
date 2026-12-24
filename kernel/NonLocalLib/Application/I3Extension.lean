module

public import NonLocalLib.Application.I3
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# I3 · Analytic continuation in the extension variable

Ghosh, Salo and Uhlmann, Analysis & PDE 13 (2020), §3, pp. 463–464.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3Extension

open Set Filter Topology MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def upper (E : Type*) := {z : E × ℝ | 0 < z.2}

/-- Propagate vanishing in one interior ball to every vertical
line and then to its boundary trace. -/
theorem boundary {w : E × ℝ → ℝ} {u : E → ℝ}
    (ha : AnalyticOnNhd ℝ w (upper E))
    (ht : ∀ x : E, Tendsto (fun y : ℝ => w (x,y)) (𝓝[>] 0) (𝓝 (u x)))
    {z : E × ℝ} (hz : z ∈ upper E) (h : w =ᶠ[𝓝 z] fun _ => 0) :
    u = 0 := by
  have hc : Convex ℝ (upper E) :=
    convex_halfSpace_gt (LinearMap.snd ℝ E ℝ).isLinear 0
  have he := ha.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc.isPreconnected hz h
  funext x
  apply tendsto_nhds_unique (ht x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (he (show (x,y) ∈ upper E from hy)).symm

-- claim: I3-t1-2@1
/-- Theorem 1.2, final continuation and mollifier steps. Given
analytic extensions for the regularized traces, interior vanishing
for each sufficiently fine regularization and convergence against
tests in the distributional limit, prove that every limiting pairing
vanishes. Deriving the interior zero set from simultaneous boundary
vanishing by a Carleman estimate and constructing these approximations
in Sobolev space are separate. -/
theorem vanishing [MeasurableSpace E] (μ : Measure E)
    (u : ℕ → E → ℝ) (w : ℕ → E × ℝ → ℝ) (test : Set (E → ℝ))
    (U : (E → ℝ) → ℝ)
    (ha : ∀ n, AnalyticOnNhd ℝ (w n) (upper E))
    (ht : ∀ n (x : E), Tendsto (fun y : ℝ => w n (x,y)) (𝓝[>] 0) (𝓝 (u n x)))
    (hz : ∀ᶠ n in atTop, ∃ z ∈ upper E, w n =ᶠ[𝓝 z] fun _ => 0)
    (hl : ∀ φ ∈ test, Tendsto (fun n => ∫ x, u n x * φ x ∂μ) atTop (𝓝 (U φ))) :
    ∀ φ ∈ test, U φ = 0 := by
  intro φ hφ
  apply tendsto_nhds_unique (hl φ hφ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz] with n hn
  obtain ⟨z,hz',h⟩ := hn
  simp [boundary (ha n) (ht n) hz' h]
#print axioms vanishing

end NonLocalLib.Application.I3Extension
