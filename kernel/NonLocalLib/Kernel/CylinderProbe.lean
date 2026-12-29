module
public import NonLocalLib.Kernel.HeightGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product tests in screen and axial coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {g : Screen e → ℝ} {a b c s t M : ℝ} {y z : Screen e}

open NonLocalLib.Kernel.SliceLimit (Test)
def probeTest (hr : 0 < r) (h : closedBall c r ⊆ Ioo a b) : Test (Icc a b) where
  φ := probe c r
  d := deriv (probe c r)
  deriv x := ((probe_smooth c r).differentiable one_ne_zero x).hasDerivAt
  continuous := (probe_smooth c r).continuous_deriv le_rfl
  compact := probe_compact c hr
  inside := (probe_support c hr).trans (h.trans Ioo_subset_Icc_self)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_bound (hg : ∀ z, |g z| ≤ M) (c r : ℝ) (x : E) :
    |cylinder e g (probe c r) x| ≤ M := by
  rw [cylinder,abs_mul,abs_of_nonneg (probe_bound _ _ _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (probe_bound _ _ _).2).trans (hg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_horizontal (he : ‖e‖ = 1) (hg : ContDiff ℝ 1 g) (q : Test (Icc a b))
    (z : Screen e) (t : ℝ) (p : Screen e) :
    fderiv ℝ (cylinder e g q.φ) (point e z t) p.val = q.φ t * fderiv ℝ g z p := by
  let F := fun s : Screen e => point e s t
  have hF : HasFDerivAt F (ℝ ∙ e)ᗮ.subtypeL z :=
    (ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt.add_const _
  have h := ((cylinder_smooth q hg).differentiable one_ne_zero (F z)).hasFDerivAt.comp z hF
  have heq : cylinder e g q.φ ∘ F = fun s => g s * q.φ t := funext fun s =>
    cylinder_val he _ _ s t
  rw [heq] at h
  have ha := h.unique ((hg.differentiable one_ne_zero z).hasFDerivAt.mul_const _)
  have hv := DFunLike.congr_fun ha p
  simpa [F,mul_comm] using hv

#print axioms cylinder_bound
#print axioms cylinder_horizontal

end NonLocalLib.Kernel.Slicing
