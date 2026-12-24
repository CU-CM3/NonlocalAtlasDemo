module

public import NonLocalLib.Application.N19GlobalRegularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two vertical contributions separated at an arbitrary height h.
They combine to give the boundary order h^s on uniform meshes. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension

variable {s h t : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

lemma derivative_first (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (ht : 0 < t) :
    ‖t^(1-2*s) * ‖deriv U t‖^2‖ ≤ constant s ^ 2 * ‖f‖^2 * t^(2*s-1) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have a := (parseval b (deriv U t)).mul_left (t^(1-2*s))
  have d := ((parseval b f).mul_left (constant s ^ 2)).mul_right (t ^ (2*s-1))
  rw [← a.tsum_eq,← d.tsum_eq]
  apply a.summable.tsum_le_tsum _ d.summable
  intro n
  rw [(first hs he hu ht).2, first_formula hs (he n) ht,boundary]
  have j := Real.rpow_pos_of_pos (he n) s
  have p := mode_range (complement hs).1 (he n) t
  have pow : t^(1-2*s) * (t^(2*s-1))^2 = t^(2*s-1) := by
    rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
    norm_num
    congr 1
    ring
  have q : (mode (1-s) (e n) t)^2 ≤ 1 := by nlinarith only [p.1,p.2]
  apply le_trans _ (mul_le_of_le_one_right
    (by positivity : 0 ≤ constant s ^ 2 * ⟪b n,f⟫^2 * t^(2*s-1)) q)
  apply le_of_eq
  calc
    _ = constant s ^ 2 * ⟪b n,f⟫^2 * (t^(1-2*s)*(t^(2*s-1))^2) *
        (mode (1-s) (e n) t)^2 := by field_simp
    _ = _ := by rw [pow]

def base (s h : ℝ) (U : ℝ → H) := ∫ y in Ioc 0 h, y^(1-2*s) * ‖deriv U y‖^2
def outer (s h : ℝ) (U : ℝ → H) :=
  ∫ y in Ioi h, y^(1-2*s) * ‖deriv (deriv U) y‖^2
def bottom (s : ℝ) := constant s ^ 2 / (2*s)
def above (s : ℝ) := verticalConstant s ^ 2 / (2-2*s)

lemma base_bound (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (hh : 0 < h) :
    base s h U ≤ bottom s * h^(2*s) * ‖f‖^2 := by
  have good : -1 < 2*s-1 := by linarith only [hs.1]
  have i : IntegrableOn (fun y => y ^ (2*s-1)) (Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp
      (intervalIntegral.intervalIntegrable_rpow' good)
  have j := i.const_mul (constant s ^ 2 * ‖f‖^2)
  have a : ∀ᵐ y ∂volume.restrict (Ioc 0 h),
      ‖y^(1-2*s) * ‖deriv U y‖^2‖ ≤ constant s ^ 2 * ‖f‖^2 * y^(2*s-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact derivative_first hs he hu hy.1
  apply (le_abs_self _).trans
  apply (norm_integral_le_of_norm_le j a).trans_eq
  rw [integral_const_mul,← intervalIntegral.integral_of_le hh.le,
    integral_rpow (Or.inl good), sub_add_cancel,Real.zero_rpow (by linarith only [hs.1] : 2*s ≠ 0)]
  unfold bottom
  ring

lemma outer_bound (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (hh : 0 < h) :
    h^2 * outer s h U ≤ above s * h^(2*s) * ‖f‖^2 := by
  have small : 2*s-2-1 < -1 := by linarith only [hs.2]
  have j := (integrableOn_Ioi_rpow_of_lt small hh).integrable.const_mul
    (verticalConstant s^2 * ‖f‖^2)
  have a : ∀ᵐ y ∂volume.restrict (Ioi h),
      ‖y^(1-2*s) * ‖deriv (deriv U) y‖^2‖ ≤
        verticalConstant s^2 * ‖f‖^2 * y^(2*s-2-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact at_height hs he hu (hh.trans hy) (by ring)
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (norm_integral_le_of_norm_le j a)) (sq_nonneg h)).trans_eq
  unfold above
  rw [integral_const_mul,integral_Ioi_rpow_of_lt small hh,sub_add_cancel]
  have eq : h ^ (2*s) = h ^ (2*s-2) * h ^ 2 := by
    rw [← Real.rpow_two h,← Real.rpow_add hh, sub_add_cancel]
  rw [eq,show 2-2*s = -(2*s-2) by ring,div_neg]
  ring

end NonLocalLib.Application.N19.Spectral
