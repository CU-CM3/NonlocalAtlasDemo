module

public import NonLocalLib.Kernel.RegionBump
public import NonLocalLib.Kernel.RegionMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From a small support to a large Laplacian

The test by the field itself turns the local moment bound into a bound
of the gradient by the radius times the Laplacian. The Neumann identity
also supplies the mean and the dual estimate for the Laplacian.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open scoped ContDiff

variable {D : Region d}

namespace Interior

variable (f : Interior D)
def source := lap D f.hessian

theorem green {v : Field D} {p : Vector D} (h : (RegionField.grad D).test v p) :
    ⟪f.source,v⟫ = -⟪f.vector,p⟫ := by rw [f.neumann.2.2 v p h,neg_neg]; rfl

theorem centered : ∫ x, f.source x ∂vol D = 0 := by
  have he := f.green (grad_const D 1)
  rw [inner_zero_right,neg_zero,L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [const_ae (vol D) 1] with x hx
  simp [hx]

theorem large (i : Fin d) {r : ℝ} (hr : 0 < r)
    (hs : tsupport f.fn ⊆ closedBall 0 r) (hf : 0 < ‖f.field‖) :
    0 < ‖f.source‖ ∧ ‖f.vector‖ ≤ 2*r*‖f.source‖ ∧ ‖f.field‖ ≤ 4*r^2*‖f.source‖ := by
  have h := f.localized i hs hf
  have hp : 0 < ‖f.vector‖ := pos_of_mul_pos_right (hf.trans_le h) (by positivity)
  have he : ‖f.vector‖^2 ≤ ‖f.source‖ * ‖f.field‖ := by
    have hm := abs_real_inner_le_norm f.source f.field
    rw [f.green f.grad,real_inner_self_eq_norm_sq,abs_neg,abs_of_nonneg (sq_nonneg _)] at hm
    exact hm
  have hg : ‖f.vector‖ ≤ 2*r*‖f.source‖ := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he,mul_le_mul_of_nonneg_left h (norm_nonneg f.source)]
  exact ⟨pos_of_mul_pos_right (hp.trans_le hg) (by positivity),hg,
    by linarith only [h,mul_le_mul_of_nonneg_left hg hr.le]⟩

theorem source_test (a : ℝ) : dual D (a • f.source - f.field) ≤ |a| * ‖f.vector‖ + ‖f.field‖ := by
  apply upper
  intro v p hv hn
  rw [inner_sub_left,real_inner_smul_left,f.green hv]
  refine (abs_sub _ _).trans (add_le_add ?_ (estimate D _ ⟨p,hv,hn⟩))
  rw [abs_mul,abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_parts D hn).2)

end Interior

end NonLocalLib.Kernel.RegionField
