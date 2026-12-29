module
public import NonLocalLib.Kernel.ChainDiscrepancy
public import NonLocalLib.Kernel.ChordLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the chord error by the displacement error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

def readError (u w : Body d → V) (y : Pair d) :=
  (radius y.1)⁻¹ * ‖u y.2 - w y.2‖

theorem chord_stable (he : 0 < ε) (u w : Body d → V) (y : Pair d) :
    |chord P ε u y - chord P ε w y| ≤
      (readError u w (step ε y) + readError u w y) / ε := by
  have hr := radius_pos y.1
  have h (x : Body d) :
      |P.read (y.1,u x) - P.read (y.1,w x)| ≤ ‖u x - w x‖ := by
    rw [← Real.norm_eq_abs]
    exact P.lipschitz _ _ _
  unfold chord
  rw [← sub_div,abs_div,abs_of_pos (mul_pos he hr), div_le_iff₀ (mul_pos he hr)]
  have heq : (readError u w (step ε y)+readError u w y)/ε * (ε * radius y.1) =
      ‖u (y.2+ε • y.1) - w (y.2+ε • y.1)‖ + ‖u y.2-w y.2‖ := by
    simp only [readError,step,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
    field_simp
  rw [heq,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

omit [MeasurableSpace V] in
theorem error_budget [SFinite μ]
    (hi : Integrable (fun ξ => (radius ξ)⁻¹) μ)
    (hu : Integrable (fun x => ‖u x - w x‖)) (ε : ℝ) :
    Integrable (fun y => (readError u w (step ε y) + readError u w y) / ε)
      (μ.prod volume) ∧
    (∫ y, (readError u w (step ε y) + readError u w y) / ε ∂μ.prod volume) =
      2 * (∫ ξ, (radius ξ)⁻¹ ∂μ) * ((∫ x, ‖u x - w x‖) / ε) := by
  have hi' : Integrable (readError u w) (μ.prod volume) := hi.mul_prod hu
  have hs : Integrable (fun y => readError u w (step ε y)) (μ.prod volume) :=
    (step_preserves μ ε).integrable_comp_of_integrable hi'
  refine ⟨(hs.add hi').div_const _,?_⟩
  rw [integral_div, integral_add hs hi']
  rw [(step_preserves μ ε).integral_comp' (readError u w)]
  unfold readError
  rw [integral_prod_mul (fun ξ => (radius ξ)⁻¹) (fun x => ‖u x - w x‖)]
  ring

#print axioms chord_stable
#print axioms error_budget

end NonLocalLib.Kernel.BondPassage
