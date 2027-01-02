module

public import NonLocalLib.Kernel.PhaseConstants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pointwise bond action and constant selections

The integral in the pointwise definition is required to exist for
almost every base point. This condition is automatic on constants
regardless of the bare kernel's integrability.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConservedPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def Action (K : X → X → ℝ) (u b : H μ) : Prop :=
  ∀ᵐ x ∂μ, Integrable (fun y => K x y * (u x-u y)) μ ∧
    b x = ∫ y, K x y * (u x-u y) ∂μ

variable {K : X → X → ℝ} {u b b' : H μ}

omit [IsFiniteMeasure μ] in
theorem Action.unique (h : Action K u b) (h' : Action K u b') : b = b' := by
  apply Lp.ext
  filter_upwards [h,h'] with x hx hy
  exact hx.2.trans hy.2.symm

theorem const_action (K : X → X → ℝ) (r : ℝ) : Action K (Const μ r) 0 := by
  filter_upwards [const_ae μ r,Lp.coeFn_zero ℝ 2 μ] with x hx hz
  have he : (fun y => K x y * (Const μ r x - Const μ r y)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [const_ae μ r] with y hy
    simp [hx,hy]
  refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
  rw [integral_congr_ae he,hz]
  simp

theorem const_smul (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    Const μ r = r • Const μ 1 := by
  apply Lp.ext
  filter_upwards [const_ae μ r,Lp.coeFn_smul r (Const μ 1),const_ae μ 1] with x hx hy hz
  simp [hx,hy,hz]

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem const_norm (r : ℝ) : ‖Const μ r‖ = |r| := by
  rw [Const,Lp.norm_toLp,eLpNorm_const]
  · simp
  · norm_num
  · exact NeZero.ne μ

theorem const_inj {r s : ℝ} : Const μ r = Const μ s ↔ r = s := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have he := (const_ae μ r).symm.trans (h ▸ const_ae μ s)
  exact he.exists.choose_spec

theorem const_selection {γ : ℝ → ℝ → Prop} {r s : ℝ} :
    selection γ (Const μ r) (Const μ s) ↔ γ r s := by
  constructor
  · intro h
    obtain ⟨x,hx,hy,hq⟩ := (h.and ((const_ae μ r).and (const_ae μ s))).exists
    rwa [hy,hq] at hx
  intro h
  filter_upwards [const_ae μ r,const_ae μ s] with x hx hy
  rwa [hx,hy]

end NonLocalLib.Kernel.ConservedPhase
