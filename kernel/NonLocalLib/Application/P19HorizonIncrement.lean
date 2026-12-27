module

public import NonLocalLib.Application.P19HorizonSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds by the L2 mass for full and projected increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


def mass (u : X → X) := ∫ x, ‖u x‖^2

def fullSq (δ : ℝ) (u : X → X) (ξ x : X) := ‖jump δ u (ξ,x)‖^2

theorem mass_nn (u : X → X) : 0 ≤ mass u := integral_nonneg fun _ => sq_nonneg _

theorem mass_int (hu : MemLp u 2 volume) : Integrable (fun x => ‖u x‖^2) :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

theorem full_bound (hu : MemLp u 2 volume) (δ : ℝ) (ξ : X) :
    Integrable (fullSq δ u ξ) ∧ (∫ x, fullSq δ u ξ x) ≤ 4 * mass u := by
  have hi := mass_int hu
  have hj := hi.comp_add_right (δ • ξ)
  have hf : MemLp (fun x => u (x+δ • ξ)-u x) 2 volume :=
    (hu.comp_measurePreserving (measurePreserving_add_right volume _)).sub hu
  have hk : Integrable (fullSq δ u ξ) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine ⟨hk,(integral_mono hk ((hj.add hi).const_mul 2) ?_).trans_eq ?_⟩
  · intro x
    change ‖u (x+δ • ξ)-u x‖^2 ≤ 2 * (‖u (x+δ • ξ)‖^2+‖u x‖^2)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans ?_
    nlinarith [sq_nonneg (‖u (x+δ • ξ)‖-‖u x‖)]
  simp only [integral_const_mul,Pi.add_apply,integral_add hj hi]
  rw [integral_add_right_eq_self (fun x => ‖u x‖^2),mass]
  ring

theorem axial_le (δ : ℝ) (u : X → X) (ξ x : X) :
    axialSq δ u ξ x ≤ fullSq δ u ξ x := by
  have hd : ‖direction ξ‖ ≤ 1 := by
    by_cases he : ξ = 0
    · simp [direction,he]
    exact le_of_eq (norm_smul_inv_norm (𝕜:=ℝ) he)
  have h := (abs_real_inner_le_norm (jump δ u (ξ,x)) (direction ξ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hd)
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h _)

theorem axial_bound (hu : MemLp u 2 volume) (δ : ℝ) (ξ : X) :
    (∫ x, axialSq δ u ξ x) ≤ 4 * mass u :=
  (integral_mono (axial_int hu δ ξ) (full_bound hu δ ξ).1 (axial_le δ u ξ)).trans
    (full_bound hu δ ξ).2

theorem axial_meas (hm : Measurable u) (δ : ℝ) :
    Measurable (Function.uncurry (axialSq δ u)) := by
  unfold Function.uncurry axialSq axial jump
  fun_prop

theorem full_meas (hm : Measurable u) (δ : ℝ) :
    Measurable (Function.uncurry (fullSq δ u)) := by
  unfold Function.uncurry fullSq jump
  fun_prop

end NonLocalLib.Application.P19.Horizon
