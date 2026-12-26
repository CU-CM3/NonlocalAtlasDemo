module

public import NonLocalLib.Application.P10FurtherAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial convolutions with a signed, not necessarily even density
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
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

namespace TimeFilter
variable {Ω : Set X} {T : ℝ} {g : X → ℝ}

def conv (g : X → ℝ) (x y : X) := g (x-y)

theorem convBound [m.IsNegInvariant] (Ω : Set X) (hg : Measurable g) (hi : Integrable g m)
    (hC : 0 < C) (hb : (∫ x, |g x| ∂m) ≤ C) : Bound (m.restrict Ω) (conv g) C := by
  refine ⟨hg.comp (measurable_fst.sub measurable_snd),hC,?_,?_⟩
  · intro x
    have hj : Integrable (fun y => |g (x-y)|) m :=
      hi.abs.comp_sub_left x
    refine ⟨hj.integrableOn,?_⟩
    apply (setIntegral_le_integral hj (Eventually.of_forall fun _ => abs_nonneg _)).trans
    rw [integral_sub_left_eq_self (fun y => |g y|)]
    exact hb
  · intro y
    have hj : Integrable (fun x => |g (x-y)|) m :=
      hi.abs.comp_sub_right y
    refine ⟨hj.integrableOn,?_⟩
    apply (setIntegral_le_integral hj (Eventually.of_forall fun _ => abs_nonneg _)).trans
    rw [integral_sub_right_eq_self (fun x => |g x|)]
    exact hb

theorem transpose (h : Bound μ k C) : Bound μ (Function.swap k) C :=
  ⟨h.measurable.comp measurable_swap,h.positive,h.column,h.row⟩

variable [IsFiniteMeasure μ]

theorem transpose_pair (h : Bound μ k C) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (u : Lp ℝ p μ) (v : Lp ℝ q μ) :
    pair μ p q (h.op hp u) v = pair μ p q u ((transpose h).op hq v) :=
  h.dualPair (transpose h) hp hq (fun _ _ => rfl) u v

end TimeFilter
end NonLocalLib.Application.P10.Periodic
