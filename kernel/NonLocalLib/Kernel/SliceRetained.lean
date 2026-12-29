module
public import NonLocalLib.Kernel.SliceCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retain bonds by checking their endpoint in physical coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

variable {e : Body d → Body d} {r : Body d → ℝ}

def destination (e : Body d → Body d) (r : Body d → ℝ) (p : Body d × Body d) :=
  p.2 + r p.1 • e p.1

def Projection.retained (U : Set (Body d)) (e : Body d → Body d) (r : Body d → ℝ)
    (f : ℝ → ℝ) (w : Body d → V) :=
  (destination e r ⁻¹' U).indicator (P.bond e r f w)

theorem Projection.meas_retained (H : Potential f a b) (hU : MeasurableSet U)
    (he : Measurable e) (hr : Measurable r) (hw : Measurable w) :
    Measurable (P.retained U e r f w) :=
  (P.meas_bond H he hr hw).indicator
    (hU.preimage (measurable_snd.add ((hr.comp measurable_fst).smul (he.comp measurable_fst))))

theorem Projection.retained_weight (H : Potential f a b) (he : 0 < ε)
    (C : ℝ) (J : ℝ → ℝ) (q x ξ : Body d) :
    weight C J ξ * P.retained U (direction q) (fun i => ε*radius i) f w (ξ,x) =
      U.indicator (fun _ => P.density C J f ε w (ξ,x)) (x+ε • ξ) := by
  by_cases hx : ξ = 0
  · simp [hx,weight,retained,density,H.origin]
  have heq : destination (direction q) (fun i => ε*radius i) (ξ,x) = x+ε • ξ := by
    simp only [destination,radial_step hx]
  by_cases hu : x+ε • ξ ∈ U
  · rw [retained,indicator_of_mem (show (ξ,x) ∈ destination (direction q)
      (fun i => ε*radius i) ⁻¹' U by rw [mem_preimage,heq]; exact hu),indicator_of_mem hu]
    exact P.radial_cancel H he C J q x ξ
  rw [retained,indicator_of_notMem (show (ξ,x) ∉ destination (direction q)
      (fun i => ε*radius i) ⁻¹' U by rw [mem_preimage,heq]; exact hu),
    indicator_of_notMem hu,mul_zero]

theorem Projection.paired_eq (H : Potential f a b) (he : 0 < ε)
    (hU : MeasurableSet U) (C : ℝ) (hj : Measurable J) (q : Body d) (hw : Measurable w) :
    (∫⁻ ξ, ∫⁻ x in U, P.retained U (direction q) (fun i => ε*radius i) f w (ξ,x)
      ∂volume ∂bondMeasure d C J) = P.paired U C J f ε w := by
  let F := P.retained U (direction q) (fun i => ε*radius i) f w
  have hF : Measurable F :=
    P.meas_retained H hU (direction_meas _) (measurable_const.mul radius_meas) hw
  have hg : Measurable (fun ξ => ∫⁻ x in U, F (ξ,x)) := hF.lintegral_prod_right'
  rw [bondMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_meas C hj) hg,paired]
  apply lintegral_congr
  intro ξ
  have hξ : Measurable (fun x => F (ξ,x)) := hF.comp (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply,← lintegral_const_mul _ hξ]
  exact lintegral_congr fun x => P.retained_weight H he C J q x ξ

#print axioms Projection.meas_retained
#print axioms Projection.retained_weight
#print axioms Projection.paired_eq

end NonLocalLib.Kernel.SliceLimit
