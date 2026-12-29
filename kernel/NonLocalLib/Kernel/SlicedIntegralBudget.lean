module
public import NonLocalLib.Kernel.SpecialSections
public import NonLocalLib.Kernel.VolumeSquares
public import NonLocalLib.Kernel.Crofton
public import NonLocalLib.Kernel.ChartSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating densities and counting jumps separately in a fixed direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {F : E → ℝ≥0∞} {N : E → E} {k : ℕ}

theorem frame_lintegral (he : ‖e‖ = 1) (hm : AEMeasurable F volume) :
    AEMeasurable (fun z : Screen e => ∫⁻ t : ℝ, F (point e z t)) volume ∧
    (∫⁻ z : Screen e, ∫⁻ t : ℝ, F (point e z t)) = ∫⁻ x, F x := by
  have hp := hm.comp_quasiMeasurePreserving (frame_volume he).quasiMeasurePreserving
  constructor
  · simpa only [Function.comp_def,frame_apply] using hp.lintegral_prod_left'
  rw [← (frame_volume he).lintegral_comp' hm,
    lintegral_prod_symm (fun p => F (frame he p)) hp]
  simp only [frame_apply]

theorem Oriented.count_bound (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) : total e J ≤ surface k E J := by
  rw [h.coarea hd he,weighted]
  have heq : (∫⁻ _x in J, ENNReal.ofReal 1 ∂surface k E) = surface k E J := by
    rw [setLIntegral_const,ENNReal.ofReal_one,one_mul]
  refine le_trans ?_ heq.le
  exact lintegral_mono_ae (h.unit_ae.mono fun x hx => ENNReal.ofReal_le_ofReal
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hx,he,mul_one])))

theorem Oriented.finite_sections (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (hj : surface k E J < ∞) :
    ∀ᵐ z : Screen e ∂volume, (chord J e z).Finite :=
  (ae_lt_top' (h.covered.measurable hd he) ((h.count_bound hd he).trans_lt hj).ne).mono
    fun _ hz => Measure.count_apply_lt_top.mp hz

#print axioms frame_lintegral
#print axioms Oriented.count_bound
#print axioms Oriented.finite_sections

end NonLocalLib.Kernel.Slicing
