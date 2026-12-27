module

public import NonLocalLib.Application.C9MorreyOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous representatives from estimates on a common full-measure set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Morrey
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


/-- A common full-measure set of pairs suffices, provided the estimate
holds on its full Cartesian square. -/
theorem extend_estimate {S : Set X} (hS : ∀ᵐ x, x ∈ S)
    (ha : 0 < a) (h : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ C*‖x-y‖^a*b) :
    ∃ v : X → ℝ, Continuous v ∧ v =ᵐ[volume] u ∧ ∀ x y, ‖v x-v y‖ ≤ C*‖x-y‖^a*b := by
  let F : S → ℝ := fun x => u x
  let modulusFn : ℝ → ℝ := fun t => C * t^a * b
  have hmodulusFn : Continuous modulusFn := (continuous_const.mul
    (continuous_id.rpow_const (fun _ => Or.inr ha.le))).mul continuous_const
  have he : modulusFn 0 = 0 := by simp [modulusFn,Real.zero_rpow ha.ne']
  have hd : Dense S := Measure.dense_of_ae hS
  have hf : UniformContinuous F := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), modulusFn t < ε :=
      (hmodulusFn.tendsto 0).eventually (gt_mem_nhds (by rw [he];exact hε))
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hh
    refine ⟨δ,hδ,?_⟩
    intro x y hxy
    rw [dist_eq_norm_sub]
    refine (h x.val x.property y.val y.property).trans_lt (hb ?_)
    simpa only [sub_zero,norm_norm,Subtype.dist_eq,dist_eq_norm_sub] using hxy
  let v := hd.extend F
  have hv : Continuous v := (hd.uniformContinuous_extend hf).continuous
  have heq (x : S) : v x = u x := hd.extend_eq hf.continuous x
  refine ⟨v,hv,?_,?_⟩
  · filter_upwards [hS] with x hx
    exact heq ⟨x,hx⟩
  apply hd.denseRange_subtypeVal.induction_on₂
    (p:=fun x y => ‖v x-v y‖ ≤ C*‖x-y‖^a*b)
  · exact isClosed_le (by fun_prop)
      (hmodulusFn.comp (show Continuous (fun z : X × X => ‖z.1-z.2‖) by fun_prop))
  intro x y
  rw [heq,heq]
  exact h x.val x.property y.val y.property

end NonLocalLib.Application.C9.Morrey
