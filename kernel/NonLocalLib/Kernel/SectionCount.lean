module
public import NonLocalLib.Kernel.ScreenLower
public import NonLocalLib.Kernel.SliceChord
public import NonLocalLib.Kernel.SliceProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump counts of sections in the slab and on a perpendicular screen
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

/-- Read the restriction using a perpendicular rather than a shifted base point. -/
def readJumps (P : Projection ι V) (D : Set (Body d)) (e : ι → Body d) (w : Body d → V)
    (i : ι) (z : Screen (e i)) :=
  jumps (chord D (e i) z) (fun t => P.read (i,w (point (e i) z t)))

omit [MeasurableSpace ι] in
theorem shift_reading (e : ι → Body d) (i : ι) (z : Screen (e i)) (r t : ℝ) :
    NonLocalLib.Kernel.SliceLimit.point e (i,point (e i) z r) t = point (e i) z (r+t) := by
  simp only [NonLocalLib.Kernel.SliceLimit.point,point,add_smul,add_assoc]

theorem read_mass (e : ι → Body d) (i : ι) (z : Screen (e i)) (r : ℝ)
    (P : Projection ι V) (D : Set (Body d)) (w : Body d → V) :
    Measure.count (jumps (windowSet D e (i,point (e i) z r))
      (P.sectionAt e w (i,point (e i) z r))) = Measure.count (readJumps P D e w i z) := by
  apply jump_mass_change (a:=r)
  · intro t
    simp only [windowSet,mem_preimage,shift_reading,chord]
  intro t
  simp only [Projection.sectionAt,shift_reading]

theorem section_bound (he : Measurable e) (hu : ∀ i, ‖e i‖ = 1)
    (hD : IsOpen D) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hs : ∀ᵐ p ∂lineMeasure μ e, FiniteSBV (windowSet D e p) (P.sectionAt e w p))
    (hupp : UpperBound (lineMeasure μ e)
      (fun p => griffith (windowSet D e p) a β (P.sectionAt e w p)) c) :
    (∫⁻ i, ∫⁻ z, ENNReal.ofReal β * Measure.count (readJumps P D e w i z) ∂volume ∂μ) ≤ c := by
  apply screen_lower he hu hupp
  filter_upwards [line_ae he hu hs] with i hi
  filter_upwards [hi] with z hz
  filter_upwards [hz] with t ht
  rw [← read_mass e i z t]
  exact sbv_jump_bound (window_open hD _ _) ht ha hb

#print axioms shift_reading
#print axioms read_mass
#print axioms section_bound

end NonLocalLib.Kernel.Slicing
