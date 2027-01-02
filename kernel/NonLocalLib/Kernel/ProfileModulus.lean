module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
public import NonLocalLib.Kernel.ProfileCompact
public import NonLocalLib.Kernel.ProfileRayleigh
public import NonLocalLib.Kernel.ProfileHighest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A maximizer remains a maximizer after taking the modulus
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

theorem norm_modulus (v : Lp ℝ 2 μ) : ‖|v|‖ = ‖v‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [Lp.coeFn_abs v] with x hx <;> simp [hx]

theorem modulus_pair (hm : Monotone A) (v : Lp ℝ 2 μ) : ⟪v,A v⟫ ≤ ⟪|v|,A |v|⟫ := by
  have hn : |A v| ≤ A |v| := by
    apply abs_le'.mpr
    rw [← map_neg]
    exact ⟨hm (le_abs_self v),hm (neg_le_abs v)⟩
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [(Lp.coeFn_le _ _).mpr hn,Lp.coeFn_abs v,Lp.coeFn_abs (A v)] with x hx hy hz
  rw [hz] at hx
  rw [Real.inner_apply,Real.inner_apply,hy]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem Upper.modulus (h : Upper A r) (hs : Symmetric A) (hm : Monotone A)
    (hv : A v = r • v) : A |v| = r • |v| := by
  apply h.null hs
  apply le_trans _ (modulus_pair hm v)
  rw [hv,norm_modulus,real_inner_smul_right,real_inner_self_eq_norm_sq]

end NonLocalLib.Kernel.ProfileFlow
