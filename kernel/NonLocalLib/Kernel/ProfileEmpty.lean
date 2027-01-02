module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
public import NonLocalLib.Kernel.ProfileCompact
public import NonLocalLib.Kernel.ProfileRayleigh
public import NonLocalLib.Kernel.ProfileHighest
public import NonLocalLib.Kernel.ProfileCone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Degenerate top value and the zero gain operator
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {v w : Lp ℝ 2 μ} {b : ℝ}
open RayleighFlow

variable {r : ℝ}

theorem Upper.nonneg (h : Upper A r) (hm : Monotone A)
    (hv : 0 ≤ v) (hv' : v ≠ 0) : 0 ≤ r := by
  have h₁ : 0 ≤ A v := (map_zero A).symm.le.trans (hm hv)
  exact nonneg_of_mul_nonneg_left ((cone_pair hv h₁).trans (h v)) (by positivity : 0 < ‖v‖^2)

theorem Upper.vanish (h : Upper A 0) (hs : Symmetric A) (hm : Monotone A) (x : Lp ℝ 2 μ) :
    A x = 0 := by
  have he (v) (hv : 0 ≤ v) : A v = 0 := by
    have hv' : 0 ≤ A v := (map_zero A).symm.le.trans (hm hv)
    simpa only [zero_smul] using h.null (v:=v) hs (by rw [zero_mul]; exact cone_pair hv hv')
  have ha := he (|x|-x) (sub_nonneg.mpr (le_abs_self _))
  rwa [map_sub,he _ (abs_nonneg _),zero_sub,neg_eq_zero] at ha

theorem Improves.eigen_pos (hi : Improves A) (hv : 0 ≤ v) (hv' : v ≠ 0)
    (he : A v = r • v) : 0 < r ∧ Positive v := by
  have hp := hi v hv hv'
  have hm := hp.pair hv hv'
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq] at hm
  have hr := pos_of_mul_pos_left hm (sq_nonneg _)
  rw [he] at hp
  refine ⟨hr,?_⟩
  filter_upwards [hp,Lp.coeFn_smul r v] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul] at hx
  exact pos_of_mul_pos_right hx hr.le

end NonLocalLib.Kernel.ProfileFlow
