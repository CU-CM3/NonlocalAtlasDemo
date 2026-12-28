module

public import NonLocalLib.Application.P2BodyHorizon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Torque integrability and angular balance with the original horizon

For the Riemann-integrable, bounded force field in §8, we need only
measurability and an essential bound on the incident pairs.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

def crossMap : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (crossLeft z).toContinuousLinearMap
    map_add' := by
      intro z w
      apply ContinuousLinearMap.ext
      intro v
      change crossLeft (z+w) v = crossLeft z v + crossLeft w v
      simp only [crossLeft,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_add,
        LinearMap.add_apply]
    map_smul' := by
      intro c z
      apply ContinuousLinearMap.ext
      intro v
      change crossLeft (c • z) v = c • crossLeft z v
      simp only [crossLeft,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_smul,
        LinearMap.smul_apply]
  }

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem weighted_cross {f g : X → Vec3} {C : ℝ}
    (hf : Integrable f ν) (hg : AEStronglyMeasurable g ν) (hc : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) :
    Integrable (fun x => crossLeft (f x) (g x)) ν := by
  have hx : Continuous (fun q : Vec3 × Vec3 => crossMap q.1 q.2) := by fun_prop
  apply ((hf.norm.const_mul ‖crossMap‖).mul_const C).mono'
    (hx.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg))
  filter_upwards [hc] with x hx
  exact (crossMap.le_opNorm₂ (f x) (g x)).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))

structure BoundedState (μ : Measure Vec3) (δ : ℝ) (F : Vec3 → Vec3 → Vec3) : Prop where
  measurable : AEStronglyMeasurable (uncurry F) ((μ.prod μ).restrict (incident δ))
  bound : ∃ C : ℝ, ∀ᵐ z ∂(μ.prod μ).restrict (incident δ), ‖F z.1 z.2‖ ≤ C

theorem BoundedState.extension [IsFiniteMeasure μ] (h : BoundedState μ δ F) :
    Integrable (uncurry (localize δ F)) (μ.prod μ) ∧
    ∃ C, ∀ᵐ z ∂μ.prod μ, ‖localize δ F z.1 z.2‖ ≤ C := by
  obtain ⟨C,hc⟩ := h.bound
  refine ⟨local_integrable (Integrable.of_bound h.measurable C hc), max C 0,?_⟩
  rw [ae_restrict_iff' (measurable_incident _)] at hc
  filter_upwards [hc] with z hz
  unfold localize
  split
  · rename_i hy
    exact (hz hy).trans (le_max_left _ _)
  · rw [norm_zero]
    exact le_max_right _ _

#print axioms weighted_cross

end NonLocalLib.Application.P2.Body
