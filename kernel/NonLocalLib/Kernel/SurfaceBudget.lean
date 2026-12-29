module
public import NonLocalLib.Kernel.SectionCount
public import NonLocalLib.Kernel.BondCrofton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surface lower bound from the one-dimensional costs of actual sections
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

def sectionsMatch (P : Projection (Body d) V) (D J : Set (Body d))
    (w : Body d → V) (q : Body d) (μ : Measure (Body d)) :=
  ∀ᵐ ξ ∂μ, ∀ᵐ z : Screen (direction q ξ) ∂volume,
    readJumps P D (direction q) w ξ z = chord J (direction q ξ) z

theorem section_mass {μ : Measure (Body d)} (hm : sectionsMatch P D J w q μ) (β : ℝ) :
    (∫⁻ ξ, ∫⁻ z, ENNReal.ofReal β * Measure.count (readJumps P D (direction q) w ξ z)
      ∂volume ∂μ) = ENNReal.ofReal β * ∫⁻ ξ, total (direction q ξ) J ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hm] with ξ hξ
  rw [total,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hξ] with z hz
  rw [hz,encounters]

theorem surface_budget (h : Covered k J) (hd : d = k+1) (hk : 0 < k)
    (hq : ‖q‖ = 1) (hC : 0 ≤ C) (hj : Measurable W)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hD : IsOpen D) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hm : sectionsMatch P D J w q (bondMeasure d C W))
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure d C W) (direction q),
      FiniteSBV (windowSet D (direction q) p) (P.sectionAt (direction q) w p))
    (hu : UpperBound (lineMeasure (bondMeasure d C W) (direction q))
      (fun p => griffith (windowSet D (direction q) p) a β (P.sectionAt (direction q) w p)) c) :
    ENNReal.ofReal (β * (C * (radialMass d W * (2 * omega k)))) * surface k (Body d) J ≤ c := by
  have hv := section_bound (direction_meas q) (dir_unit hq) hD ha hb hs hu
  rwa [section_mass hm β,h.bond_area hd hk hq hC hj hp hW,← mul_assoc,
    ← ENNReal.ofReal_mul hb] at hv

#print axioms section_mass
#print axioms surface_budget

end NonLocalLib.Kernel.Slicing
