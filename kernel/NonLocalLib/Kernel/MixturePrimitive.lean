module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A positive primitive for a complex exponential mixture

Integrating after multiplication by the complex rate keeps a real
nonnegative primitive, even for a genuinely nonsymmetric law.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.MixtureOrbit

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {z : ℂ} {b y r : ℝ}

def mode (z : ℂ) (y r : ℝ) := Complex.exp (-(z*y)*r)

def primitive (z : ℂ) (b y : ℝ) := (1 - (mode z y b).re)/y

theorem modulus : ‖mode z y r‖ = Real.exp (-(z.re*y)*r) := by
  simp [mode,Complex.norm_exp,Complex.mul_re]

theorem bound (hz : 0 < z.re) (hy : 0 < y) (hr : 0 ≤ r) : ‖mode z y r‖ ≤ 1 := by
  rw [modulus,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hz hy).le) hr

theorem nonneg (hz : 0 < z.re) (hy : 0 < y) (hb : 0 ≤ b) :
    0 ≤ primitive z b y :=
  div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (bound hz hy hb))) hy.le

theorem limit (hz : 0 < z.re) (hy : 0 < y) :
    Tendsto (fun n : ℕ => primitive z n y) atTop (𝓝 (y⁻¹)) := by
  have he : Tendsto (fun n : ℕ => mode z y n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [modulus]
    exact Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_neg_of_pos (mul_pos hz hy)))
  simpa only [primitive,Function.comp_def,Complex.zero_re,sub_zero,one_div] using
    (tendsto_const_nhds (x := (1:ℝ)) |>.sub (Complex.continuous_re.continuousAt.tendsto.comp he)).div_const y

theorem formula (hz : 0 < z.re) (hy : 0 < y) (hb : 0 ≤ b) :
    (∫ r in Ioc (0:ℝ) b, z * mode z y r).re = primitive z b y := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have hc : -(z*(y:ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hz' (by exact_mod_cast hy.ne'))
  rw [← intervalIntegral.integral_of_le hb,intervalIntegral.integral_const_mul]
  unfold mode primitive
  rw [integral_exp_mul_complex hc,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have aux (w : ℂ) : z * ((w-1) / -(z*(y:ℂ))) = (1-w)/y := by
    have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    field_simp
    ring
  rw [aux,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  rfl

#print axioms formula
#print axioms limit

end NonLocalLib.Kernel.MixtureOrbit
