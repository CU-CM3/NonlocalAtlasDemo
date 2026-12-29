module
public import NonLocalLib.Kernel.VolumeSquares
public import NonLocalLib.Kernel.SectionCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting the full line energy to the perpendicular base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {e : ι → Body d}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {P : Projection ι V} {D : Set (Body d)} {a β : ℝ} {c : ℝ≥0∞}

def correctSlope (P : Projection ι V) (D : Set (Body d)) (w : Body d → V)
    (e : ι → Body d) (F : ι → Body d → ℝ) :=
  ∀ i, ∀ᵐ z : Screen (e i) ∂volume, ∀ᵐ t ∂volume.restrict (chord D (e i) z),
    EssentialDerivAt (fun s => P.read (i,w (point (e i) z s))) (F i (point (e i) z t)) t

def readCost (P : Projection ι V) (D : Set (Body d)) (w : Body d → V) (e : ι → Body d)
    (a β : ℝ) (F : ι → Body d → ℝ) (i : ι) (z : Screen (e i)) :=
  ENNReal.ofReal a * squareCost (chord D (e i) z) (F i ∘ point (e i) z) +
    ENNReal.ofReal β * Measure.count (readJumps P D e w i z)

theorem cost_bound {F : ι → Body d → ℝ} (he : Measurable e) (hu : ∀ i, ‖e i‖ = 1)
    (hD : IsOpen D) (ha : 0 ≤ a) (hb : 0 ≤ β) (hF : correctSlope P D w e F)
    (hs : ∀ᵐ p ∂lineMeasure μ e, FiniteSBV (windowSet D e p) (P.sectionAt e w p))
    (hupp : UpperBound (lineMeasure μ e)
      (fun p => griffith (windowSet D e p) a β (P.sectionAt e w p)) c) :
    (∫⁻ i, ∫⁻ z, readCost P D w e a β F i z ∂volume ∂μ) ≤ c := by
  apply screen_lower he hu hupp
  filter_upwards [line_ae he hu hs] with i hi
  filter_upwards [hi,hF i] with z hz hf
  filter_upwards [hz] with t ht
  have ho : IsOpen (chord D (e i) z) := hD.preimage (isometry_point (hu i) z).continuous
  exact le_of_eq (sbv_translate (b:=t) ho (window_open hD _ _) ht ha hb
    (f:=F i ∘ point (e i) z) hf
    (fun x => by simp only [windowSet,mem_preimage,shift_reading,chord])
    (fun x => by simp only [Projection.sectionAt,shift_reading]))

#print axioms cost_bound

end NonLocalLib.Kernel.Slicing
