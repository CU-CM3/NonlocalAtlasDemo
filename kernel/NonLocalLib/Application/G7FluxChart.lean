module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxLocal
public import NonLocalLib.Application.G7IncrementResults
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The sign and single power in the actual edge formula (66)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

open NonLocalLib.Application.G7Flat

variable {d : ℕ} {Φ : ℝ → ℝ} {B p F h β : ℝ} {u : Vec d → ℝ}
    {E : Type} [MetricSpace E] [MeasurableSpace E] {μ : Measure E}

structure Lift (L : Flat d μ F) (x : E) (U : E → ℝ) (u : Vec d → ℝ) : Prop where
  metric : ∀ y, ‖L.v x y‖ = dist x y
  value : ∀ y, dist x y < 1/2 → u (L.v x y) = U y

def edge (Φ : ℝ → ℝ) (p h : ℝ) (u : Vec d → ℝ) (z : Vec d) :=
  Φ ‖z‖ * psi p (u 0-u (h • z))

variable {L : Flat d μ F} {x : E} {U : E → ℝ}

theorem chart_edge (R : Radial Φ B) (hh : 0 < h) (ht : h ≤ 1/4)
    (hl : Lift L x U u) (p : ℝ) (y : E) :
    Increment.term Φ U p h x y = edge Φ p h u ((scale L hh ht).r x y) := by
  have hdist : ‖h⁻¹ • L.v x y‖ = dist x y / h := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hl.metric,div_eq_inv_mul]
  change Increment.term Φ U p h x y = edge Φ p h u (h⁻¹ • L.v x y)
  rw [Increment.term,edge,hdist]
  by_cases hn : dist x y < 1/2
  · have h0 := hl.value x (by norm_num)
    rw [L.diagonal] at h0
    rw [smul_inv_smul₀ hh.ne',hl.value y hn,h0,psi,mul_assoc]
  have hc : 2 ≤ dist x y/h := (le_div_iff₀ hh).mpr (by linarith)
  simp [R.cutoff _ hc]

theorem chart_sum (R : Radial Φ B) (hp : 3 ≤ p) (hh : 0 < h) (ht : h ≤ 1/4)
    (hl : Lift L x U u) (hu : Continuous u) :
    (∫ y, Increment.term Φ U p h x y ∂μ) = h^d * (-(h^(p-1)) *
      ∫ z, scaled p h (L.f x) u z ∂κ d Φ) := by
  let A := scale L hh ht
  have hm : Measurable (edge Φ p h u) :=
    (R.meas.comp measurable_norm).mul
      ((continuous_psi hp).measurable.comp (measurable_const.sub
        (hu.measurable.comp (by fun_prop))))
  have hs (z : Vec d) (hz : 2 ≤ ‖z‖) : edge Φ p h u z = 0 := by
    rw [edge,R.cutoff _ hz,zero_mul]
  simp_rw [chart_edge R hh ht hl p]
  rw [A.distribution x _ hm hs,integral_kernel R,← integral_const_mul (-(h^(p-1)))]
  apply congrArg (fun a : ℝ => h^d * a)
  apply integral_congr_ae
  filter_upwards with z
  change edge Φ p h u z * L.f x (h • z) = _
  rw [edge,scaling p hh,scaled]
  ring

end NonLocalLib.Application.G7.Flux
