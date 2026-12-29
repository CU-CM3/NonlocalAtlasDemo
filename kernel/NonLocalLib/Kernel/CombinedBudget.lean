module
public import NonLocalLib.Kernel.ScreenEnergy
public import NonLocalLib.Kernel.SurfaceBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous control of volume and surface energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {P : Projection (Body d) V} {D : Set (Body d)} {a β : ℝ} {c : ℝ≥0∞}

theorem split_cost {F : Body d → Body d → ℝ} (hq : ‖q‖ = 1)
    (hD : IsOpen D) (hi : ∀ ξ, IntegrableOn (F ξ) D) (ξ : Body d) :
    ENNReal.ofReal a * bulkMass D (F ξ) +
      (∫⁻ z, ENNReal.ofReal β * Measure.count (readJumps P D (direction q) w ξ z)) ≤
        ∫⁻ z, readCost P D w (direction q) a β F ξ z := by
  rw [← bulk_split (dir_unit hq ξ) hD (hi ξ),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_lintegral_add _ _

theorem combined_budget {F : Body d → Body d → ℝ} (h : Covered k J) (hd : d = k+1) (hk : 0 < k)
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hj : Measurable W)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hD : IsOpen D) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hF : correctSlope P D w (direction q) F) (hi : ∀ ξ, IntegrableOn (F ξ) D)
    (hm : sectionsMatch P D J w q (bondMeasure d C W))
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure d C W) (direction q),
      FiniteSBV (windowSet D (direction q) p) (P.sectionAt (direction q) w p))
    (hu : UpperBound (lineMeasure (bondMeasure d C W) (direction q))
      (fun p => griffith (windowSet D (direction q) p) a β (P.sectionAt (direction q) w p)) c) :
    ENNReal.ofReal a * (∫⁻ ξ, bulkMass D (F ξ) ∂bondMeasure d C W) +
    ENNReal.ofReal (β * (C * (radialMass d W * (2 * omega k)))) * surface k (Body d) J ≤ c := by
  have hv := cost_bound (direction_meas q) (dir_unit hq) hD ha hb hF hs hu
  have hh := (lintegral_mono (μ:=bondMeasure d C W) fun ξ =>
    split_cost (a:=a) (β:=β) (P:=P) (w:=w) hq hD hi ξ).trans hv
  have hs' := (le_lintegral_add _ _).trans hh
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, section_mass hm β,
    h.bond_area hd hk hq hC hj hp hW,← mul_assoc,← ENNReal.ofReal_mul hb] at hs'
  exact hs'

#print axioms split_cost
#print axioms combined_budget

end NonLocalLib.Kernel.Slicing
