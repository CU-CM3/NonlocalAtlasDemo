module

public import NonLocalLib.Kernel.SliceBundle
public import NonLocalLib.Kernel.SliceRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Removal of the artificial direction at zero and cancellation of the radial weight -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w : Body d → V} {z : ℕ → Body d → V} {q : Body d} {δ : ℕ → ℝ}

variable (P : Projection (Body d) V)

/-- Position integral first. Here C is the paper's normalization,
and J the influence function on the unit ball. -/
def Projection.potential (U : Set (Body d)) (C : ℝ) (J f : ℝ → ℝ) (ε : ℝ)
    (w : Body d → V) : ℝ≥0∞ :=
  ∫⁻ x in U, ∫⁻ ξ in Metric.ball (0:Body d) 1,
    ENNReal.ofReal (C * J ‖ξ‖ / ε *
      f ((P.read (ξ,w (x+ε • ξ))-P.read (ξ,w x))^2 / (ε*‖ξ‖)))

theorem radial_step {ξ : Body d} (hx : ξ ≠ 0) (q : Body d) (ε : ℝ) :
    (ε*radius ξ) • direction q ξ = ε • ξ := by
  simp only [direction,radius,hx,ite_false,smul_smul,mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),mul_one]

theorem Projection.radial_cancel (H : Potential f a b) (he : 0 < ε)
    (C : ℝ) (J : ℝ → ℝ) (q : Body d) (x ξ : Body d) :
    weight C J ξ * P.bond (direction q) (fun i => ε*radius i) f w (ξ,x) =
    ENNReal.ofReal (C * J ‖ξ‖ / ε *
      f ((P.read (ξ,w (x+ε • ξ))-P.read (ξ,w x))^2 / (ε*‖ξ‖))) := by
  by_cases hx : ξ = 0
  · simp [hx,weight,H.origin]
  simp only [weight,bond,radial_step hx]
  simp only [radius,hx,ite_false]
  have hn := norm_pos_iff.mpr hx
  rw [← ENNReal.ofReal_mul' (div_nonneg (H.nonneg (by positivity)) (by positivity))]
  congr 1
  field_simp

theorem Projection.energy_eq (H : Potential f a b) (he : 0 < ε)
    (C : ℝ) (hj : Measurable J) (q : Body d) (hw : Measurable w) :
    P.energy (bondMeasure d C J) U (direction q) (fun i => ε*radius i) f w =
      P.potential U C J f ε w := by
  let F := P.bond (direction q) (fun i => ε*radius i) f w
  have hF : Measurable F := P.meas_bond H (direction_meas _) (measurable_const.mul radius_meas) hw
  have hg : Measurable (fun ξ => ∫⁻ x in U, F (ξ,x)) := hF.lintegral_prod_right'
  let G := fun (ξ x : Body d) => weight C J ξ * F (ξ,x)
  have hG : Measurable (Function.uncurry G) :=
    ((weight_meas C hj).comp measurable_fst).mul hF
  have h (ξ : Body d) : weight C J ξ * (∫⁻ x in U, F (ξ,x)) = ∫⁻ x in U, G ξ x :=
    (lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))).symm
  rw [energy,bondMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_meas C hj) hg]
  change (∫⁻ ξ in Metric.ball (0:Body d) 1, weight C J ξ * (∫⁻ x in U, F (ξ,x))) = _
  simp_rw [h]
  rw [lintegral_lintegral_swap hG.aemeasurable,potential]
  exact lintegral_congr fun x => lintegral_congr fun ξ => P.radial_cancel H he C J q x ξ

#print axioms radial_step
#print axioms Projection.radial_cancel
#print axioms Projection.energy_eq
end NonLocalLib.Kernel.SliceLimit
