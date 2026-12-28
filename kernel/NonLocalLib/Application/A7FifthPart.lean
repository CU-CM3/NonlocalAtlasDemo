module

public import NonLocalLib.Kernel.SquareRates
public import NonLocalLib.Kernel.RayleighFlow
public import NonLocalLib.Application.A7FifthExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Dirichlet part of the actual L¹ generator on L²

The bounded jump integral preserves L². The identity loss is the
one in (19). The state is extended by zero in the gain term.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

open Jump.Square
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open NonLocalLib.Application.A7Domain

theorem killed_preserves (a : Jump.Rate X) (u : Lp ℝ 2 μ) :
    MemLp (⇑(killed a μ (forget μ u))) 2 μ := by
  have hi : MemLp (⇑(forget μ u)) 2 μ := (Lp.memLp u).ae_eq (forget_ae u).symm
  exact ((preserved a (Jump.zero X) u).sub hi).ae_eq (Lp.coeFn_sub _ _).symm

theorem killed_square (a : Jump.Rate X) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ u, ∀ᵐ x ∂μ, B u x = (∫ y, a.k x y * u y ∂μ) - u x) ∧
      (∀ u t, 0 ≤ t → forget μ (evolve B u t) =
        evolve (killed a μ) (forget μ u) t) ∧
      ∀ u t, 0 ≤ t → ‖evolve B u t‖ ≤
        Real.exp (-RayleighFlow.bottom B (fun _ => True) * t) * ‖u‖ := by
  obtain ⟨B,hB,he⟩ := lift (killed a μ) (killed_preserves a)
  refine ⟨B,fun u => ?_,he,fun u t ht => ?_⟩
  · have hf := forget_ae (B u)
    rw [hB] at hf
    filter_upwards [hf,killed_ae a (forget μ u),forget_ae u] with x hx hv hw
    rw [← hx,hv,hw]
    congr 1
    apply integral_congr_ae
    filter_upwards [forget_ae u] with y hy
    rw [hy]
  · simpa only [sub_zero] using RayleighFlow.subtract B (fun _ => True) u
      0 (map_zero _) (fun _ _ => trivial) ht

#print axioms killed_square

end NonLocalLib.Application.A7.Fifth
