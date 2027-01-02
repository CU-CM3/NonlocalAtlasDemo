module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
public import NonLocalLib.Kernel.ProfileCompact
public import NonLocalLib.Kernel.ProfileRayleigh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive kernels and the real cone in L²
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {v w : Lp ℝ 2 μ} {b : ℝ}
open RayleighFlow

variable {r : ℝ}

def Positive (v : Lp ℝ 2 μ) := ∀ᵐ x ∂μ, 0 < v x

def Improves (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  ∀ w, 0 ≤ w → w ≠ 0 → Positive (A w)

omit [IsFiniteMeasure μ] in
theorem positive_test {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 < f x) (hw : 0 ≤ w) (hw' : w ≠ 0)
    (hi : Integrable (fun y => f y * w y) μ) : 0 < ∫ y, f y * w y ∂μ := by
  have hn : 0 ≤ᵐ[μ] fun y => f y*w y := by
    filter_upwards [hf,(Lp.coeFn_nonneg _).mpr hw] with y hy hz
    exact mul_nonneg hy.le hz
  apply (integral_nonneg_of_ae hn).lt_of_ne
  intro he
  apply hw'
  apply Lp.ext
  have h := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  filter_upwards [hf,h,Lp.coeFn_zero ℝ 2 μ] with x hx hy hz
  rw [hz]
  exact (mul_eq_zero.mp hy).resolve_left hx.ne'

omit [IsFiniteMeasure μ] in
theorem Positive.pair (hv : Positive v) (hw : 0 ≤ w) (hw' : w ≠ 0) : 0 < ⟪v,w⟫ := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact positive_test hv hw hw' ((Lp.memLp _).integrable_mul (Lp.memLp _))

theorem Gain.improves (hg : Gain k A) (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 < k.k x y) :
    Improves A := by
  intro w hw hn
  filter_upwards [hk,hg w] with x hx hy
  rw [hy]
  exact positive_test hx hw hn ((row_mem k _).integrable_mul (Lp.memLp _))

theorem Gain.monotone (hg : Gain k A) (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ k.k x y) :
    Monotone A := by
  intro v w hvw
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hk,hg v,hg w] with x hx hy hz
  rw [hy,hz]
  refine integral_mono_ae ((row_mem k _).integrable_mul (Lp.memLp _))
    ((row_mem k _).integrable_mul (Lp.memLp _)) ?_
  filter_upwards [hx,(Lp.coeFn_le _ _).mpr hvw] with y ha hb
  exact mul_le_mul_of_nonneg_left hb ha

omit [IsFiniteMeasure μ] in
theorem cone_pair (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ ⟪v,w⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr hv,(Lp.coeFn_nonneg _).mpr hw] with x hx hy
  rw [Real.inner_apply]
  exact mul_nonneg hx hy

end NonLocalLib.Kernel.ProfileFlow
