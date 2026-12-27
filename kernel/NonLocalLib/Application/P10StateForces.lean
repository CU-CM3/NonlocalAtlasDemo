module

public import NonLocalLib.Application.P10StateForce
public import NonLocalLib.Application.P10StateTimeTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P10, Theorem 4.4. Space-time two-scale limit of the three forces
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {Ω : Set (V d)}

variable (D : Medium d Y) (S : Scales Ω Y)
local notation "μ" => Measure.restrict volume Ω

variable (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) [IsFiniteMeasure (Measure.restrict volume Ω)]

variable [NeZero d]
local notation "𝒟" => Pairing.vector (S.pairing volume ν hp hq) (Fin d)
local notation "Eₚ" => Fin d → Lp ℝ p (Measure.restrict volume Ω)
local notation "Zₚ" => Fin d → Lp ℝ p (Measure.prod (Measure.restrict volume Ω) ν)
local notation "Uₚ" => Fin d → Lp C(Y,ℝ) p (Measure.restrict volume Ω)


omit [NeZero d] in
theorem slow_tests : HasLift ((S.bridge volume ν hq).vector (Fin d)) := by
  apply HasLift.vector
  exact ⟨Coeff.lift q μ Y,fun n v => Coeff.lift_id S.P (S.e n) v⟩

namespace Medium

def forces : Entry 𝒟 := Entry.matrix (D.force S ν hp hq)

def physicalForce (n : ℕ) : (Eₚ) →L[ℝ] (Eₚ) := (D.forces S ν hp hq).direct.micro n

def limitForce : (Zₚ) →L[ℝ] (Zₚ) := (D.forces S ν hp hq).direct.effective

/-- The effective force on regular data determines the full product-space
force uniquely. Its long gains average over the remote coordinate and
its short gains use the periodic shifted bond integral. -/
theorem on_regular (u : Uₚ) : D.limitForce S ν hp hq (component (Fin d) (includeTest ν μ) u) =
    component (Fin d) (includeTest ν μ) ((D.forces S ν hp hq).direct.regular u) :=
  (D.forces S ν hp hq).direct.compatible u

-- claim: P10-t4-4@1
/-- Published Theorem 4.4, pp. 1444–1448. With a bounded open body, the
specified periodic material and integrable bond profiles, two-scale
convergence against all time-dependent tests implies convergence of the
physical forces to a bounded linear image. The full sequence works,
so no further subsequence is needed. We may even start in space-time
Lᵖ, dispensing with continuity and a common sup-in-time bound. -/
theorem force_limit {t : ℝ}
    {v : ℕ → Lp (Eₚ) p (volume.restrict (Icc 0 t))}
    {u : Lp (Zₚ) p (volume.restrict (Icc 0 t))}
    (h : InTime 𝒟 q v u) :
    InTime 𝒟 q (fun n => (D.physicalForce S ν hp hq n).compLpL p _ (v n))
      ((D.limitForce S ν hp hq).compLpL p _ u) :=
  (D.forces S ν hp hq).time_transfer hq (slow_tests S ν hq) h

#print axioms force_limit
#print axioms on_regular

end Medium

end NonLocalLib.Application.P10.Periodic.State
