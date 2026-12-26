module

public import NonLocalLib.Application.E6ColumnWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The dual weight realizes boundary evaluation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

theorem pair (hσ : σ ∈ Ioo (0:ℝ) 2) (hτ : τ ∈ Ioo (0:ℝ) 2)
    (hu : Continuous u) (hku : HasCompactSupport u)
    (hv : Continuous v) (hkv : HasCompactSupport v) :
    inner ℂ (ray hσ hu hku) (ray hτ hv hkv) =
      ((∫ y, weight σ y * weight τ y * (u y * v y) ∂vertical : ℝ) : ℂ) := by
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(slot_mem hσ hu hku).coeFn_toLp,(slot_mem hτ hv hkv).coeFn_toLp] with y hy hy'
  rw [ray,ray,hy,hy',RCLike.inner_apply]
  simp only [slot,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem same (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hu : Continuous u) (hku : HasCompactSupport u)
    (hv : Continuous v) (hkv : HasCompactSupport v) :
    inner ℂ (ray hσ hu hku) (ray hσ hv hkv) =
      ((∫ y, y^(1-σ) * (u y * v y) ∂vertical : ℝ) : ℂ) := by
  rw [pair]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [weight,Real.mul_self_sqrt (Real.rpow_nonneg (le_of_lt hy) _)]

theorem opposite (hσ : σ ∈ Ioo (0:ℝ) 2) :
    2-σ ∈ Ioo (0:ℝ) 2 := ⟨sub_pos.mpr hσ.2,sub_lt_self _ hσ.1⟩

theorem dual (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hu : Continuous u) (hku : HasCompactSupport u)
    (hv : Continuous v) (hkv : HasCompactSupport v) :
    inner ℂ (ray (opposite hσ) hu hku) (ray hσ hv hkv) =
      ((∫ y, u y * v y ∂vertical : ℝ) : ℂ) := by
  rw [pair]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : 0 < y := hy
  rw [weight,weight,← Real.sqrt_mul (Real.rpow_nonneg h.le _),
    ← Real.rpow_add h,show 1-(2-σ)+(1-σ) = 0 by ring,Real.rpow_zero,Real.sqrt_one,one_mul]

def boundary (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) : Fiber :=
  WithLp.toLp 2 (ray (opposite hσ) (p.smooth.continuous_deriv le_rfl) p.compact.deriv,
    ray (opposite hσ) p.smooth.continuous p.compact)

theorem evaluation (hσ : σ ∈ Ioo (0:ℝ) 2) (p q : Height) :
    inner ℂ (boundary hσ p) (column hσ q) = ((-(p.val 0 * q.val 0) : ℝ) : ℂ) := by
  simp only [boundary,column,WithLp.prod_inner_apply,dual,← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  have h₁ : Integrable (fun y => deriv p.val y * q.val y) vertical := ((p.smooth.continuous_deriv le_rfl).mul q.smooth.continuous).integrable_of_hasCompactSupport
    (μ := vertical) (p.compact.deriv.mul_right (f' := q.val))
  have h₂ : Integrable (fun y => p.val y * deriv q.val y) vertical := (p.smooth.continuous.mul (q.smooth.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
    (μ := vertical) (p.compact.mul_right (f' := deriv q.val))
  have he : (∫ y, deriv (p.val * q.val) y ∂vertical) = -(p.val 0 * q.val 0) :=
    HasCompactSupport.integral_Ioi_deriv_eq (p.smooth.mul q.smooth)
      (p.compact.mul_right (f' := q.val)) 0
  rw [← integral_add h₁ h₂,← he]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => ((p.diff y).mul (q.diff y)).deriv.symm

#print axioms evaluation

end Column

end NonLocalLib.Application.E6Continue
