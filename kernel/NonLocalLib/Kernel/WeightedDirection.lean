module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Length and direction in a field of real Hilbert spaces

With the zero value at zero, the normalized field is a measurable
selection of subgradients of the norm. Multiplication by any scalar
L² weight puts that selection back in the vector L² space.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.WeightedDirection

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unit (v : E) := ‖v‖⁻¹ • v

theorem unit_bound (v : E) : ‖unit v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv,unit]
  rw [unit,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem unit_continuous {v : E} (hv : v ≠ 0) : ContinuousAt unit v :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

theorem unit_self (v : E) : ⟪unit v,v⟫ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  rw [unit,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have h := norm_pos_iff.mpr hv
  field_simp

theorem supports (v w : E) : ⟪unit v,w-v⟫ ≤ ‖w‖-‖v‖ := by
  rw [inner_sub_right,unit_self]
  exact sub_le_sub (le_trans (real_inner_le_norm _ _)
    (mul_le_of_le_one_left (norm_nonneg _) (unit_bound v))) le_rfl

variable (q : Lp ℝ 2 μ) (Y : Lp E 2 μ)

theorem unit_mem : MemLp (fun x => q x • unit (Y x)) 2 μ := by
  apply (Lp.memLp q).of_le
  · exact (Lp.aestronglyMeasurable q).smul
      ((Lp.stronglyMeasurable Y).norm.measurable.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Y))
  exact Eventually.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (unit_bound _)

def vector : Lp E 2 μ := (unit_mem q Y).toLp _

theorem vector_ae : vector q Y =ᵐ[μ] fun x => q x • unit (Y x) :=
  (unit_mem q Y).coeFn_toLp

theorem vector_bound : ∀ᵐ x ∂μ, ‖vector q Y x‖ ≤ ‖q x‖ := by
  filter_upwards [vector_ae q Y] with x hx
  rw [hx,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_bound _)

def total : ℝ := ∫ x, q x * ‖Y x‖ ∂μ

omit [InnerProductSpace ℝ E] in
theorem finite : Integrable (fun x => q x * ‖Y x‖) μ :=
  (Lp.memLp q).integrable_mul (Lp.memLp Y).norm

theorem subgradient (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (Z : Lp E 2 μ) :
    ⟪vector q Y,Z-Y⟫ ≤ total q Z - total q Y := by
  rw [L2.inner_def,total,total,← integral_sub (finite q Z) (finite q Y)]
  refine integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) _ _) ((finite q Z).sub (finite q Y)) ?_
  filter_upwards [vector_ae q Y,Lp.coeFn_sub Z Y,hq] with x hx hy hp
  simp only [hx,hy,Pi.sub_apply,real_inner_smul_left,← mul_sub]
  exact mul_le_mul_of_nonneg_left (supports _ _) hp

#print axioms unit_mem
#print axioms subgradient

end NonLocalLib.Kernel.WeightedDirection
