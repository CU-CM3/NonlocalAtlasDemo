module

public import NonLocalLib.Kernel.SobolevRellich
public import NonLocalLib.Kernel.SobolevBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The bounded-order defect is compact on the Dirichlet space

The normalized Laplacian symbol tends to one. Its deficit factors
through the same physical restriction as the potential. This avoids a
separate boundary regularity or smooth extension hypothesis.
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

open scoped Classical

def principal (s : ℝ) : ℝ := (2 * π) ^ (2*s)

def deficit (s : ℝ) (ξ : E) : ℂ :=
  ((principal s * (1 - (‖ξ‖^2 / (1+‖ξ‖^2))^s) * (1+‖ξ‖^2)^(s/2) : ℝ) : ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem deficit_bound (hs : 0 < s) (hl : s < 1) :
    L2Multiplier.Bound (principal s) (deficit (E:=E) s) where
  nonneg := by unfold principal; positivity
  measurable := by unfold deficit; fun_prop
  le ξ := by
    let z := ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)
    have hz : 0 ≤ z := by unfold z; positivity
    have hz' : z ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1 + ‖ξ‖ ^ 2)).mpr (by linarith)
    have he := rpow_le_one hz hz' hs.le
    have hp : 0 < principal s := by unfold principal; positivity
    have hm : z ≤ z^s := by
      simpa using rpow_le_rpow_of_exponent_ge' hz hz' hs.le hl.le
    have hn : (1+‖ξ‖^2)^(s/2) ≤ 1+‖ξ‖^2 := by
      simpa using rpow_le_rpow_of_exponent_le
        (show 1 ≤ 1+‖ξ‖^2 from le_add_of_nonneg_right (sq_nonneg _))
        (show s/2 ≤ 1 by linarith)
    rw [deficit,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr he)) (by positivity)),mul_assoc]
    apply mul_le_of_le_one_right hp.le
    refine (mul_le_mul (sub_le_sub_left hm 1) hn (by positivity)
      (sub_nonneg.mpr hz')).trans ?_
    unfold z
    field_simp
    linarith

def defectOp (s : ℝ) : Data E →L[ℂ] Data E :=
  (L2Multiplier.op volume (principal s) (deficit s)).comp
    (fourierCLM ℂ (Data E))

theorem principal_split (hs : 0 < s) (hl : s < 1) (x : Data E) :
    defectOp s (field s x) = (principal s : ℂ) • x - laplace s x := by
  change L2Multiplier.op volume (principal s) (deficit s)
    (𝓕 (𝓕⁻ (L2Multiplier.op volume 1 (liftWeight s) x) : Data E)) = _
  rw [fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [(deficit_bound hs hl).apply_ae (L2Multiplier.op volume 1 (liftWeight s) x),
    (lift_bound hs.le).apply_ae x,Lp.coeFn_sub ((principal s : ℂ) • x) (laplace s x),
    Lp.coeFn_smul (principal s : ℂ) x,laplace_ae hs.le x] with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.sub_apply,h₄,Pi.smul_apply,smul_eq_mul,h₅,← mul_assoc]
  have he : deficit s ξ * liftWeight s ξ = principal s - symbol s ξ := by
    rw [deficit,liftWeight,← Complex.ofReal_mul,mul_assoc,← rpow_add (by positivity),
      show s / 2 + -s / 2 = 0 by ring,rpow_zero,mul_one,symbol,principal]
    push_cast
    ring
  rw [he,sub_mul]

#print axioms principal_split

end NonLocalLib.Kernel.FractionalObservation
