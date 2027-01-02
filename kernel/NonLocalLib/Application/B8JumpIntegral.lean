module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpTails
public import NonLocalLib.Application.B8JumpBoundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · both orientations of the exterior flux with the exact energy constant
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

theorem rows (ha : 0 < α) (l r c : ℝ) :
    (∀ x, Integrable (fun y => oneWay l r α c (x,y))) ∧
    (fun x => ∫ y, oneWay l r α c (x,y)) = (Ioo l r).indicator (density l r α c) := by
  constructor
  · intro x
    by_cases hx : x ∈ Ioo l r
    · exact (inside ha hx c).1
    simp [oneWay,hx]
  · funext x
    by_cases hx : x ∈ Ioo l r
    · rw [indicator_of_mem hx]
      exact (inside ha hx c).2
    simp [oneWay,hx]

theorem directed (ha : 0 < α) (ha' : α < 1) (hl : l < r) (hc : 0 < c) :
    Integrable (oneWay l r α c) (volume.prod volume) ∧
    ∫ z, oneWay l r α c z ∂volume.prod volume = scale α c*(r-l)^(1-α)/2 := by
  have hm : Measurable (oneWay l r α c) := by
    unfold oneWay
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
        measurable_const (measurable _ _)) measurable_const
  have hp (z : ℝ × ℝ) : 0 ≤ oneWay l r α c z := by
    unfold oneWay
    split_ifs <;> first | exact le_rfl | exact nonneg α hc z
  have he (x y : ℝ) : ‖oneWay l r α c (x,y)‖ = oneWay l r α c (x,y) :=
    (Real.norm_of_nonneg (hp _))
  obtain ⟨h₁,h₂⟩ := rows ha l r c
  obtain ⟨hi,hval⟩ := profile ha' hl c
  have hI : Integrable (oneWay l r α c) (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ h₁,?_⟩
    simp_rw [he]
    rw [h₂]
    exact hi.integrable_indicator measurableSet_Ioo
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI,h₂,integral_indicator measurableSet_Ioo,hval]

theorem interval (ha : 0 < α) (ha' : α < 1) (hl : l < r) (hc : 0 < c) :
    Integrable (integrand (kernel α c) (step l r)) (volume.prod volume) ∧
    ∫ z, integrand (kernel α c) (step l r) z ∂volume.prod volume =
      scale α c*(r-l)^(1-α) := by
  obtain ⟨hi,he⟩ := directed ha ha' hl hc
  rw [split]
  have hj : Integrable (fun z => oneWay l r α c z.swap) (volume.prod volume) := hi.swap
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_prod_swap,he]
  ring

end NonLocalLib.Application.B8.Jump
