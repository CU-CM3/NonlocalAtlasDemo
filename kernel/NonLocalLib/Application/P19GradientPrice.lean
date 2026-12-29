module
public import NonLocalLib.Application.P19Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The energy paired with the cohesive gradient counts both orientations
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

open NonLocalLib.Application.P18P19.BondFlow
open NonLocalLib.Kernel.Trajectory
variable {k : Radial} {p : Profile} {dim : 2 ≤ d}

theorem offset_integrable (L : Material J f K a b) (dim : 2 ≤ d)
    (hp : ∀ r, p.value r = f (r^2)) (hU : IsOpen U) (u : SliceField U (Body d))
    (k : Radial) (S : Set (Body d)) :
    Integrable (fun z => p.value ((Cohesive.bonds dim k).strain u z))
      ((Cohesive.bonds dim k).measure S) := by
  have hc : Continuous p.value := continuous_iff_continuousAt.mpr
    (fun t => (p.derivative t).continuousAt)
  have hi := ((Cohesive.bonds dim k).estimate hU.measurableSet S u).1
  apply (hi.integrable_sq.const_mul a).mono'
    (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (p.nonneg _),hp]
  have h := tangential_limit L.concave L.continuous L.initial L.start L.stop _
    (sq_nonneg ((Cohesive.bonds dim k).strain u z))
  rwa [NonLocalLib.Kernel.SliceLimit.extend,max_eq_right (sq_nonneg _)] at h

theorem row_int (L : Material J f K a b) (he : 0 < ε)
    (hw : Measurable w) (y : Body d) :
    Integrable (fun ξ => Horizon.fee ε f w ξ y) (Horizon.bonds d J) := by
  have := Horizon.finite_bonds (L.influence d)
  obtain ⟨B,hB⟩ := L.cohesive.bound
  have hj := (Horizon.fee_meas he L.cohesive hw).comp
    (show Measurable (fun ξ : Space d => (ξ,y)) by fun_prop)
  simp only [Function.comp_def,Function.uncurry] at hj
  refine (integrable_const B).mono' hj.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (Horizon.fee_nn he L.cohesive _ _ _)]
  exact hB _ (div_nonneg (sq_nonneg _) (mul_nonneg he.le (norm_nonneg _)))

theorem offset_window (L : Material J f K a b) (hq : ‖q‖ = 1) (dim : 2 ≤ d)
    (hp : ∀ r, p.value r = f (r^2)) (hk : k.J = J)
    (hU : IsOpen U) (u : SliceField U (Body d)) (S : Set (Body d)) :
    ENNReal.ofReal (∫ z, p.value ((Cohesive.bonds dim k).strain u z)
      ∂(Cohesive.bonds dim k).measure S) =
      (longitudinal hq).potential S (normalization d) J f k.ε (zeroOutside u) := by
  have hi := offset_integrable L dim hp hU u k S
  have : SFinite (Cohesive.bonds dim k).m := (Cohesive.bonds dim k).sfinite
  have := Horizon.finite_bonds (L.influence d)
  have hm := Horizon.fee_meas k.radius L.cohesive (zero_meas hU u)
  let g := fun y z => p.value ((Cohesive.bonds dim k).strain u (z,y))
  have hj : Integrable (fun y => ∫ z, g y z ∂(Cohesive.bonds dim k).m)
      (volume.restrict S) := hi.integral_prod_right
  have hn : 0 ≤ᵐ[volume.restrict S] fun y => ∫ z, g y z ∂(Cohesive.bonds dim k).m :=
    .of_forall fun _ => integral_nonneg fun _ => p.nonneg _
  let G := fun p : Space d × Body d => ENNReal.ofReal (Horizon.fee k.ε f (zeroOutside u) p.1 p.2)
  have hF : Measurable G := hm.ennreal_ofReal
  have hG : Measurable (fun y => ∫⁻ ξ, G (ξ,y) ∂Horizon.bonds d J) :=
    hF.lintegral_prod_left'
  rw [Interaction.measure,integral_prod_symm _ hi,
    ofReal_integral_eq_lintegral_ofReal hj hn,
    product_formula L hq k.radius (zero_meas hU u),
    lintegral_prod_symm _ hF.aemeasurable,ENNReal.div_eq_inv_mul,← lintegral_const_mul _ hG]
  apply lintegral_congr
  intro y
  have hj' := row_int L k.radius (zero_meas hU u) y
  have hl : 0 ≤ᵐ[Horizon.bonds d J] fun ξ => Horizon.fee k.ε f (zeroOutside u) ξ y :=
    .of_forall fun _ => Horizon.fee_nn k.radius L.cohesive _ _ _
  dsimp only [g]
  rw [offset_row dim k hp,hk,← Horizon.bonds_formula (L.influence d),
    ENNReal.ofReal_div_of_pos (mul_pos k.radius (Horizon.omega_pos d)),
    ofReal_integral_eq_lintegral_ofReal hj' hl,ENNReal.div_eq_inv_mul]

-- claim: P19-t5-3@2
/-- Equations (2.12)–(2.13). The all-center energy used by
the zero-extended gradient agrees exactly with the longitudinal
energy on all of space. Its finite-horizon value need not be
substituted for an interior-start potential. -/
theorem force_price (L : Material J f K a b) (hq : ‖q‖ = 1) (dim : 2 ≤ d)
    (hp : ∀ r, p.value r = f (r^2)) (hk : k.J = J)
    (hU : IsOpen U) (u : SliceField U (Body d)) :
    ENNReal.ofReal (Cohesive.potential dim k p u) = exteriorPrice hq J f k.ε u :=
  offset_window L hq dim hp hk hU u univ

#print axioms offset_integrable
#print axioms row_int
#print axioms offset_window
#print axioms force_price

end NonLocalLib.Application.P19Slicing
