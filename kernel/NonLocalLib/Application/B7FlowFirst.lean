module

public import NonLocalLib.Application.B7FlowProbes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · The energy comparison on its full domain and on the zero-exterior graph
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

def First (s r : E × E → ℝ≥0∞) (C : ℝ) :=
  ∀ u : E → ℝ, MemLp u 2 volume → squared s u < ⊤ →
    squared r u ≤ ENNReal.ofReal (C^2) * squared s u

theorem test_energy (hm : Measurable s) (hs : ∀ z, s (Prod.swap z) = s z) (hL : Moment s)
    (f : Probe E) : squared s f.val < ⊤ := by
  let d := scalar (∅ : Set E) (realPart s) (fun _ => 0) (fun _ => 0)
  have hg : MemLp (d.grad d.k f.val) 2 ν :=
    finite_increment hm.ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
      (fun z => congrArg ENNReal.toReal (hs z)) hL.real f.property.1 f.property.2
  have hi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  rw [squared_eq (Ω := ∅) (a := fun _ => 0) (q := fun _ => 0) (hL.off hm)]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun z => sq_nonneg (d.grad d.k f.val z)))).mp hi.hasFiniteIntegral

theorem First.off (h : First s r C) (hm : Measurable s) (hs : ∀ z, s (Prod.swap z) = s z)
    (hL : Moment s) (hr : Measurable r) : Off r := by
  apply finite_off hr
  intro f
  have he := test_energy hm hs hL f
  exact (h _ (f.property.1.continuous.memLp_of_hasCompactSupport f.property.2) he).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he)

theorem full_energy (h : Off s)
    (u : (scalar Ω (realPart s) a q).space) :
    squared s ((scalar Ω (realPart s) a q).state u) =
      ENNReal.ofReal (‖(scalar Ω (realPart s) a q).field u‖^2) := by
  let d := scalar Ω (realPart s) a q
  have hi := (memLp_two_iff_integrable_sq (Lp.memLp (d.field u)).aestronglyMeasurable).mp
    (Lp.memLp (d.field u))
  rw [squared_eq (Ω := Ω) (a := a) (q := q) h,← real_inner_self_eq_norm_sq,L2.inner_def]
  have he : (∫ z, ⟪d.field u z,d.field u z⟫ ∂ν) = ∫ z, (d.field u z)^2 ∂ν := by
    simp only [Real.inner_apply,sq]
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [d.field_eq u] with z hz
  rw [hz]
  rfl

end NonLocalLib.Application.B7.Flow
