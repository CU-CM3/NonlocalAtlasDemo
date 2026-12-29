module
public import NonLocalLib.Application.AmbientRadon
public import NonLocalLib.Application.P19BoundedDeformation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The correct mixed coefficient of the symmetric distributional derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}

theorem work_test_add (hw : IntegrableOn w U) (h : TestOn U φ) (g : TestOn U ψ)
    (p q : Body d) :
    work U w (φ+ψ) p q = work U w φ p q + work U w ψ p q := by
  rw [work,work,work,← integral_add (local_integrable hw h.diff h.compact p q)
    (local_integrable hw g.diff g.compact p q)]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_add (h.diff.differentiable one_ne_zero x)
    (g.diff.differentiable one_ne_zero x),_root_.add_apply,mul_add]

theorem work_test_scale (h : TestOn U φ) (p q : Body d) (c : ℝ) :
    work U w (c • φ) p q = c * work U w φ p q := by
  rw [work,work,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_const_smul (h.diff.differentiable one_ne_zero x) c,
    _root_.smul_apply,smul_eq_mul,mul_left_comm]

/-- The scalar component p·(Ew)q with the distributional minus sign. -/
def component (U : Set (Body d)) (w : Body d → Body d)
    (p q : Body d) (φ : Body d → ℝ) :=
  -(work U w φ p q + work U w φ q p) / 2

theorem component_test (hw : IntegrableOn w U)
    (C : ℝ) (hc : ∀ φ, Probe U φ → |work U w φ p q + work U w φ q p| ≤ C) :
    Cost U (component U w p q) (C / 2) := by
  constructor
  · intro φ ψ h g
    simp only [component,work_test_add hw h g]
    ring
  · intro c φ h
    simp only [component,work_test_scale h]
    ring
  intro φ h hf
  rw [component,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (hc φ ⟨h.diff,h.compact,h.inside,hf⟩) (by norm_num)

#print axioms work_test_add
#print axioms work_test_scale
#print axioms component_test

end NonLocalLib.Application.P19.BoundedDeformation
