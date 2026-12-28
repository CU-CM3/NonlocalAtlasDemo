module

public import NonLocalLib.Kernel.SquarePairing
public import NonLocalLib.Kernel.RayleighFlow
public import NonLocalLib.Application.A7FifthConservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Constant equilibria and conservation of the integral

Compute in the mass space, then return to the L² realization.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

open Jump.Square
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def zeroAverage (u : Lp ℝ 2 μ) : Prop := (∫ x, u x ∂μ) = 0

def center (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_const ((∫ x, u x ∂μ) / μ.real univ)).toLp _

theorem center_ae (u : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, center u x = (∫ y, u y ∂μ) / μ.real univ :=
  (memLp_const _).coeFn_toLp

theorem centered (hm : μ.real univ ≠ 0) (u v : Lp ℝ 2 μ)
    (hv : (∫ x, v x ∂μ) = ∫ x, u x ∂μ) :
    zeroAverage (v - center u) := by
  unfold zeroAverage
  rw [integral_congr_ae (Lp.coeFn_sub v (center u))]
  simp only [Pi.sub_apply]
  rw [integral_sub
    (memLp_one_iff_integrable.mp (in_one v)) (memLp_one_iff_integrable.mp (in_one (center u))),
    integral_congr_ae (center_ae u),hv,integral_const,smul_eq_mul,
    mul_div_cancel₀ _ hm,sub_self]

theorem constant_equilibrium (a : Jump.Rate X) (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hB : ∀ u, ∀ᵐ x ∂μ, B u x = ∫ y, Jump.transfer a a (⇑u) x y ∂μ)
    (u : Lp ℝ 2 μ) : B (center u) = 0 := by
  apply Lp.ext
  filter_upwards [hB (center u),Lp.coeFn_zero ℝ 2 μ,center_ae u] with x hx hz hc
  rw [hx,hz,Pi.zero_apply,← integral_zero X ℝ (μ:=μ)]
  apply integral_congr_ae
  filter_upwards [center_ae u] with y hy
  rw [Jump.transfer,hc,hy,sub_self]

theorem total (a : Jump.Rate X) (hs : ∀ x y, a.k x y = a.k y x)
    (u v : Lp ℝ 2 μ) {t : ℝ} (ht : 0 ≤ t)
    (hv : forget μ v = evolve (Jump.generator a a μ) (forget μ u) t) :
    (∫ x, v x ∂μ) = ∫ x, u x ∂μ := by
  rw [← integral_congr_ae (forget_ae v),hv,Jump.mass a a hs _ ht]
  exact integral_congr_ae (forget_ae u)

#print axioms centered
#print axioms constant_equilibrium

end NonLocalLib.Application.A7.Fifth
