module
public import NonLocalLib.Application.P19WindowData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical energy in an arbitrary observation window
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

variable (L : Material J f K a b) (hq : ‖q‖ = 1)
include L hq

theorem product_formula (he : 0 < ε)
    (hm : Measurable w) (S : Set (Body d)) :
    (longitudinal hq).potential S (normalization d) J f ε w =
      (∫⁻ p, ENNReal.ofReal (Horizon.fee ε f w p.1 p.2)
        ∂(Horizon.bonds d J).prod (volume.restrict S)) /
          ENNReal.ofReal (ε * Horizon.omega d) := by
  let F := fun p : Body d × Body d => ENNReal.ofReal (Horizon.fee ε f w p.1 p.2)
  have hF : Measurable F := (Horizon.fee_meas he L.cohesive hm).ennreal_ofReal
  have hG : Measurable (fun ξ => ∫⁻ x in S, F (ξ,x)) := hF.lintegral_prod_right'
  have hJ : Measurable (fun ξ : Body d => ENNReal.ofReal (J ‖ξ‖)) :=
    (L.meas.comp measurable_id.norm).ennreal_ofReal
  have hG' : Measurable (fun ξ => (ENNReal.ofReal (ε * Horizon.omega d))⁻¹ *
      ∫⁻ x in S, F (ξ,x)) := measurable_const.mul hG
  rw [← (longitudinal hq).potential_extend he,
    (longitudinal hq).position_first L.meas L.profile.measurable hm,
    lintegral_prod _ hF.aemeasurable,ENNReal.div_eq_inv_mul,
    ← lintegral_const_mul _ hG,Horizon.bonds,
    lintegral_withDensity_eq_lintegral_mul _ hJ hG']
  apply setLIntegral_congr_fun measurableSet_ball
  intro ξ hξ
  have hξ' : Measurable (fun x => F (ξ,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply,← mul_assoc,← lintegral_const_mul _ hξ']
  exact lintegral_congr fun y => L.density hq he w hξ y

-- claim: P19-t6-5@2
/-- Published equations (1.2)–(1.5) and (6.115). This equality
keeps the volume normalization, the full ball about each starting
point, and the zero exterior in the original displacement class. -/
theorem physical_slice (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : 0 < ε) (u : SliceField U (Body d)) :
    ENNReal.ofReal (Horizon.PD ε J f u) =
      (longitudinal hq).potential U (normalization d) J f ε (zeroOutside u) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hω := Horizon.omega_pos d
  have := Horizon.finite_bonds (L.influence d)
  have hi := Horizon.fee_prod (D := U) (μ := Horizon.bonds d J) he L.cohesive
    (Horizon.ext_meas hU.measurableSet u)
  rw [Horizon.pd_formula hU.measurableSet he L.cohesive (L.influence d),
    product_formula L hq he (zero_meas hU u),ENNReal.ofReal_div_of_pos (by positivity)]
  have hnn : 0 ≤ᵐ[(Horizon.bonds d J).prod (volume.restrict U)]
      Function.uncurry (Horizon.fee ε f (Horizon.extension u)) :=
    Eventually.of_forall fun _ => Horizon.fee_nn he L.cohesive _ _ _
  have h := ofReal_integral_eq_lintegral_ofReal hi hnn
  rw [integral_prod _ hi] at h
  exact congrArg (· / ENNReal.ofReal (ε * Horizon.omega d)) h

#print axioms product_formula
#print axioms physical_slice

end NonLocalLib.Application.P19Slicing
