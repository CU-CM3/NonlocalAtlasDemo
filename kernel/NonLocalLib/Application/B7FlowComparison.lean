module

public import NonLocalLib.Application.B7FlowInputs
public import NonLocalLib.Application.B7FlowUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Deriving the two graph estimates from the full comparison hypotheses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

namespace Inputs
variable (H : Inputs p r C D)
include H

theorem bound (Ω : Set E) (u : (data Ω p r).space) :
    (∫⁻ z, ENNReal.ofReal (((data Ω p r).grad (realPart r) ((data Ω p r).state u) z)^2) ∂ν)
      ≤ ENNReal.ofReal ((C*‖u‖)^2) := by
  let d := data Ω p r
  have ht := H.first.off H.measurable_sym (sym_swap p) H.localMoment H.comparator
  have he : squared (sym p) (d.state u) = ENNReal.ofReal (‖d.field u‖^2) :=
    full_energy (H.localMoment.off H.measurable_sym) u
  have hf := H.first (d.state u) (Lp.memLp _) (he.trans_lt ENNReal.ofReal_lt_top)
  rw [he,squared_eq (Ω := Ω) (a := anti p) (q := realPart r) ht,
    ← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow] at hf
  exact hf.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg H.c (norm_nonneg _)) (mul_le_mul_of_nonneg_left (field_le u) H.c) _))

theorem comparison (Ω : Set E) : Comparison (data Ω p r) C D := by
  refine ⟨H.c,H.d,H.comparator.ennreal_toReal,H.measurable_anti,measurable_const,
    fun _ => by simp [data,scalar],fun _ => ENNReal.toReal_nonneg,H.compat_real,H.bound Ω,?_⟩
  filter_upwards [H.second] with x hx
  refine le_trans (le_of_eq (lintegral_congr ?_)) hx
  intro y
  change ENNReal.ofReal ((anti p (x,y) / √((r (x,y)).toReal))^2) = _
  rw [div_pow,sq_sqrt ENNReal.toReal_nonneg]

theorem dense (hΩ : IsOpen Ω) (x : X) (hx : ∀ᵐ z, z ∉ Ω → x z = 0) :
    x ∈ closure (range (data Ω p r).state) :=
  initial hΩ H.measurable_sym.ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (fun z => congrArg ENNReal.toReal (sym_swap p z)) H.localMoment.real x hx

#print axioms comparison
end Inputs

end NonLocalLib.Application.B7.Flow
