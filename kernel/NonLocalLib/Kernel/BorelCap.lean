module
public import NonLocalLib.Kernel.CountableCap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Borel dependence of one-sided approximate limits on point, normal and value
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
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
variable {X : Type*} [MeasurableSpace X] {aX : X → ℝ} {xX nX : X → E} {cX : X → F}

theorem measurable_cap_error (hu : Measurable u) (hx : Measurable xX)
    (hn : Measurable nX) (hc : Measurable cX) (r : ℝ) :
    Measurable fun s => capError u (xX s) (nX s) (cX s) r := by
  let P := {p : X × E | p.2 ∈ capRegion (xX p.1) (nX p.1) r}
  have hP : MeasurableSet P := by
    exact (measurableSet_lt (measurable_snd.dist (hx.comp measurable_fst)) measurable_const).inter
      (measurableSet_lt measurable_const ((show Continuous (fun z : E × E => ⟪z.1,z.2⟫) by fun_prop).measurable.comp
        ((hn.comp measurable_fst).prodMk (measurable_snd.sub (hx.comp measurable_fst)))))
  let v := fun p : X × E => ‖u p.2 - cX p.1‖
  have hf : Measurable v := ((hu.comp measurable_snd).sub (hc.comp measurable_fst)).norm
  have he : (fun s => capError u (xX s) (nX s) (cX s) r) =
      fun s => ∫ y, P.indicator v (s,y) := by
    funext s
    rw [capError,← integral_indicator (measurable_cap _ _ _)]
    rfl
  rw [he]
  exact (hf.indicator hP).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_cap_bound (hu : Measurable u) (hx : Measurable xX)
    (hn : Measurable nX) (hc : Measurable cX) (ha : Measurable aX) (t : ℝ) :
    MeasurableSet {s | capBound u (xX s) (nX s) (cX s) (aX s) t} := by
  simp only [capBound,ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_cap_error hu hx hn hc q) (ha.mul_const _)

theorem measurable_cap_trace (hu : Measurable u) (hi : Integrable u volume)
    (hx : Measurable xX) (hn : Measurable nX) (hc : Measurable cX) :
    MeasurableSet {s | capTrace u (xX s) (nX s) (cX s)} := by
  simp only [capTrace_iff_bounds hi,ofPred_forall,ofPred_exists,ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter
      (measurable_cap_bound hu hx hn hc measurable_const t)

#print axioms measurable_cap_error
#print axioms measurable_cap_bound
#print axioms measurable_cap_trace

end NonLocalLib.Kernel.Slicing
