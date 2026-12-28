module

public import NonLocalLib.Kernel.RadialPairing
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Fractional Laplacian between opposite Sobolev orders

In the Bessel coordinates for Hˢ and H⁻ˢ the angular multiplier has the
bounded symbol (2π)^(2s)·(‖ξ‖²/(1+‖ξ‖²))^s. The zero mode is included.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

def symbol (s : ℝ) (ξ : E) : ℂ :=
  ((2 * π) ^ (2*s) * (‖ξ‖ ^ 2 / (1+‖ξ‖^2)) ^ s : ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bounded (hs : 0 ≤ s) : L2Multiplier.Bound ((2*π)^(2*s)) (symbol (E:=E) s) where
  nonneg := by positivity
  measurable := by unfold symbol; fun_prop
  le ξ := by
    rw [symbol,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (rpow_le_one (by positivity) ?_ hs)
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left zero_le_one

def laplace (s : ℝ) : Data E →L[ℂ] Data E :=
  L2Multiplier.op volume ((2*π)^(2*s)) (symbol s)

theorem laplace_bound (hs : 0 ≤ s) : ‖laplace (E:=E) s‖ ≤ (2*π)^(2*s) :=
  (bounded hs).op_norm _

theorem laplace_ae (hs : 0 ≤ s) (v : Data E) :
    ⇑(laplace s v) =ᵐ[volume] fun ξ => symbol s ξ * v ξ :=
  (bounded hs).apply_ae v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem multiplier (s : ℝ) (ξ : E) :
    (((1+‖ξ‖^2)^(s/2):ℝ):ℂ) * symbol s ξ =
      ((2*π*‖ξ‖)^(2*s):ℝ) * (((1+‖ξ‖^2)^(-s/2):ℝ):ℂ) := by
  rw [symbol,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity : 0 ≤ 2*π) (norm_nonneg ξ),
    div_eq_mul_inv ((‖ξ‖^2)^s),← Real.rpow_neg (by positivity : 0 ≤ 1+‖ξ‖^2), ← Real.rpow_natCast_mul (norm_nonneg _)]
  have he : (1+‖ξ‖^2)^(s/2) * (1+‖ξ‖^2)^(-s) = (1+‖ξ‖^2)^(-s/2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [← he]
  norm_num
  ring

#print axioms laplace_bound
#print axioms multiplier

end NonLocalLib.Kernel.FractionalObservation
