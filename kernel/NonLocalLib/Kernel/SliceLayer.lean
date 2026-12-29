module
public import NonLocalLib.Kernel.SliceWindowLimit
public import NonLocalLib.Kernel.SliceField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an exterior layer to a displacement class in L²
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

def OuterLayer (U : Set (Body d)) (ε : ℝ) (w : Body d → V) :=
  ∀ y ∉ U, (∃ x ∈ U, dist y x < 2*ε) → w y = 0

theorem Projection.keep_layer (hU : MeasurableSet U) (he : 0 < ε)
    (hz : OuterLayer U ε w) (C : ℝ) (J f : ℝ → ℝ) :
    P.potential U C J f ε (U.indicator w) = P.potential U C J f ε w := by
  unfold Projection.potential
  apply setLIntegral_congr_fun hU
  intro x hx
  apply setLIntegral_congr_fun measurableSet_ball
  intro ξ hξ
  have hy : U.indicator w (x+ε • ξ) = w (x+ε • ξ) := by
    by_cases h : x+ε • ξ ∈ U
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h,hz _ h ⟨x,hx,?_⟩]
    rw [mem_ball,dist_zero_right] at hξ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    nlinarith
  dsimp only
  rw [hy,indicator_of_mem hx]

theorem Projection.potential_congr {v : Body d → V} (hw : Measurable w) (hv : Measurable v)
    (ha : w =ᵐ[volume] v) (hj : Measurable J) (hf : Measurable (extend f))
    (he : 0 < ε) (C : ℝ) (U : Set (Body d)) :
    P.potential U C J f ε w = P.potential U C J f ε v := by
  rw [← P.potential_extend he C J f w,← P.potential_extend he C J f v,
    P.position_first hj hf hw,P.position_first hj hf hv]
  apply lintegral_congr
  intro ξ
  have h := (measurePreserving_add_right volume (ε • ξ)).quasiMeasurePreserving.ae_eq_comp ha
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_of_ae h] with x hx hy
  change w (x+ε • ξ) = v (x+ε • ξ) at hy
  simp only [density,hx,hy]

variable [BorelSpace V]
theorem Projection.layer_class {x : SliceField U V} (hU : IsOpen U)
    (hw : Measurable w) (h₀ : OuterLayer U ε w) (hx : w =ᵐ[volume.restrict U] ⇑x)
    (hj : Measurable J) (hf : Measurable (extend f)) (he : 0 < ε) (C : ℝ) :
    P.potential U C J f ε w = P.potential U C J f ε (zeroOutside x) := by
  rw [← P.keep_layer hU.measurableSet he h₀]
  apply P.potential_congr (hw.indicator hU.measurableSet) (zero_meas hU x) _ hj hf he
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hx] with t ht
  by_cases h : t ∈ U
  · rw [indicator_of_mem h,zeroOutside,indicator_of_mem h,ht h]
  rw [indicator_of_notMem h,zeroOutside,indicator_of_notMem h]

#print axioms Projection.keep_layer
#print axioms Projection.potential_congr
#print axioms Projection.layer_class

end NonLocalLib.Kernel.SliceLimit
