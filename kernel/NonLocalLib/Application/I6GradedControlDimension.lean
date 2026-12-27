module

public import NonLocalLib.Application.I6GradedLocalControls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cell averages determine all degrees of freedom of a piecewise constant control
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable {s a b Y γ : ℝ} {d N M : ℕ} {h C A ρ : ℝ}
    {ι σ Z : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Z]
    {X F G Tr : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup Tr] [Module ℝ Tr] [Lattice Tr]
    {B : Base (Lp ℝ 2 ν) F}
    {U : Submodule ℝ F} {W : Submodule ℝ (Lp ℝ 2 ν)}
    {T : Board d h C N ι σ} {parts : ι → Set X}
namespace Cylinder

omit [DecidableEq ι] in
theorem cell_injection [IsFiniteMeasure ν] (C : Cells ν parts W) :
    ∃ f : W →ₗ[ℝ] (ι → ℝ), Function.Injective f := by
  let χ (i : ι) := (C.test i).choose
  let f : W →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => (innerₗ _ (χ i)).comp W.subtype)
  refine ⟨f,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro v hv
  have hz (i : ι) : ∀ᵐ x ∂ν, x ∈ parts i → v.val x = 0 := by
    have he : ⟪χ i,v.val⟫ = 0 := congrFun hv i
    have hi := (C.test i).choose_spec.2
    have hint : ⟪χ i,v.val⟫ = ∫ x in parts i, v.val x ∂ν := by
      rw [L2.inner_def,← integral_indicator (C.measurable i)]
      apply integral_congr_ae
      filter_upwards [hi] with x hx
      change χ i x = _ at hx
      rw [Real.inner_apply,hx]
      by_cases h : x ∈ parts i <;> simp [h]
    obtain ⟨e,he'⟩ := C.step _ v.property i
    rw [hint,integral_congr_ae he',setIntegral_const,smul_eq_mul] at he
    have h0 := (mul_eq_zero.mp he).resolve_left (C.positive i).ne'
    exact (ae_restrict_iff' (C.measurable i)).mp (h0 ▸ he')
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [C.cover,ae_all_iff.mpr hz,Lp.coeFn_zero ℝ 2 ν] with x hx h h0
  obtain ⟨i,hi⟩ := hx
  exact (h i hi).trans h0.symm

omit [DecidableEq ι] in
theorem cell_finite [IsFiniteMeasure ν] (C : Cells ν parts W) : FiniteDimensional ℝ W := by
  obtain ⟨f,h⟩ := cell_injection C
  exact FiniteDimensional.of_injective f h

end Cylinder

end NonLocalLib.Application.I6.Graded
