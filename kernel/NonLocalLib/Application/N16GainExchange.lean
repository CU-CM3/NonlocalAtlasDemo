module

public import NonLocalLib.Application.N16GainSchur
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Integration against a convolution majorant on either variable
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

def left (h g : X → ℝ) (p : X × X) := h (p.1 - p.2) * g p.1
def right (h g : X → ℝ) (p : X × X) := h (p.1 - p.2) * g p.2

theorem left_int (hh : Measurable h) (hg : Measurable g) (hi : Integrable h) (hj : Integrable g) :
    Integrable (left h g) μ₂ := by
  have hm : Measurable (left h g) := by unfold left; fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall
    (fun x => (hi.comp_sub_left x).mul_const (g x)),?_⟩
  simp only [left,norm_mul,integral_mul_const,integral_sub_left_eq_self (fun x => ‖h x‖)]
  exact hj.norm.const_mul _

theorem right_int (hh : Measurable h) (hg : Measurable g) (hi : Integrable h) (hj : Integrable g) :
    Integrable (right h g) μ₂ := by
  have hm : Measurable (right h g) := by unfold right; fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall
    (fun x => (hi.comp_sub_right x).mul_const (g x)),?_⟩
  simp only [right,norm_mul,integral_mul_const,integral_sub_right_eq_self (fun x => ‖h x‖)]
  exact hj.norm.const_mul _

theorem left_eq (hl : Integrable (left h g) μ₂) :
    (∫ p, left h g p ∂μ₂) = (∫ x,h x) * ∫ y,g y := by
  rw [integral_prod _ hl]
  simp only [left,integral_mul_const,integral_sub_left_eq_self h,integral_const_mul]

theorem right_eq (hr : Integrable (right h g) μ₂) :
    (∫ p, right h g p ∂μ₂) = (∫ x,h x) * ∫ y,g y := by
  rw [integral_prod_symm _ hr]
  simp only [right,integral_mul_const,integral_sub_right_eq_self h,integral_const_mul]

end NonLocalLib.Application.N16.Gain
