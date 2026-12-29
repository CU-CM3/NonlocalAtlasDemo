module
public import NonLocalLib.Kernel.ProbeBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform pairing on arbitrary sets of bond origins
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {φ : Body d → ℝ} {L : Body d → ℝ}

theorem test_budget {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (P : Projection (Body d) V) {ψ : Body d → V}
    [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hs : tsupport ψ ⊆ U) (hb : ∀ y, |chord P ε ψ y| ≤ M)
    {F : Pair d → ℝ} (hf : Quadratic (μ.prod volume) F C) (S : Set (Body d)) :
    |∫ y, F y * chord P ε ψ y ∂μ.prod (volume.restrict S)| ≤
      C + 2 * ∫ y, insideCost U M y ∂μ.prod volume := by
  let R := insideCost U M
  have hi : Integrable R (μ.prod volume) :=
    ((integrable_indicator_iff hU).mpr (integrable_const _)).comp_snd μ
  have hr : Integrable (fun y => R (step ε y)) (μ.prod volume) := (step_preserves μ ε).integrable_comp_of_integrable hi
  have ht : Integrable (fun y => (F y)^2 + (R y + R (step ε y))) (μ.prod volume) :=
    hf.mem.integrable_sq.add (hi.add hr)
  have hle : μ.prod (volume.restrict S) ≤ μ.prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hp (y : Pair d) : ‖F y * chord P ε ψ y‖ ≤
      (F y)^2 + (R y + R (step ε y)) := by
    rw [Real.norm_eq_abs,abs_mul]
    have h := test_chord_support P hs hb y
    refine le_trans ?_ (add_le_add_right h ((F y)^2))
    nlinarith [sq_abs (F y),sq_abs (chord P ε ψ y),
      sq_nonneg (|F y| - |chord P ε ψ y|)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ht.mono_measure hle) (.of_forall hp)).trans
    ((integral_mono_measure hle (.of_forall fun y => (norm_nonneg _).trans (hp y)) ht).trans ?_)
  rw [integral_add hf.mem.integrable_sq (show Integrable (fun y => R y + R (step ε y))
    (μ.prod volume) from hi.add hr),integral_add hi hr,
    (step_preserves μ ε).integral_comp' R,two_mul]
  exact add_le_add hf.bound le_rfl

#print axioms test_budget

end NonLocalLib.Kernel.BondPassage
