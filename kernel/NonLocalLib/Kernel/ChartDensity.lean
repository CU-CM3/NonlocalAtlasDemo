module
public import NonLocalLib.Kernel.OrientedCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cosine-weighted surface measure and its exact fiber measures
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

def projected (k : ℕ) (J : Set E) (N : E → E) (e : E) :=
  ((surface k E).restrict J).withDensity (fun x => ENNReal.ofReal |⟪N x,e⟫|)

def fiber (J : Set E) (e : E) (z : Screen e) : Measure ℝ :=
  Measure.count.restrict (chord J e z)

def accumulate (J : Set E) (e : E) (f : E → ℝ≥0∞) (z : Screen e) :=
  ∫⁻ t, f (point e z t) ∂fiber J e z

theorem Oriented.projected_apply (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (ht : MeasurableSet T) :
    projected k J N e T = total e (T ∩ J) := by
  rw [projected,withDensity_apply _ ht,Measure.restrict_restrict ht]
  exact ((h.restrict inter_subset_right (ht.inter h.borel)).coarea hd he).symm

omit [FiniteDimensional ℝ E] in
theorem accumulate_indicator (he : ‖e‖ = 1) (ht : MeasurableSet T) (c : ℝ≥0∞) :
    accumulate J e (T.indicator fun _ => c) = fun z => c * encounters e (T ∩ J) z := by
  funext z
  have hi : (fun t => T.indicator (fun _ => c) (point e z t)) =
      (chord T e z).indicator (fun _ => c) := by
    ext t
    by_cases h : point e z t ∈ T <;> simp [chord,indicator,h]
  rw [accumulate,fiber,hi,setLIntegral_indicator
    (show MeasurableSet (chord T e z) from ht.preimage (isometry_point he z).continuous.measurable),setLIntegral_const,
    encounters,chord,chord,chord,preimage_inter]

omit [FiniteDimensional ℝ E] in
theorem accumulate_add {f g : E → ℝ≥0∞} (he : ‖e‖ = 1) (hf : Measurable f) :
    accumulate J e (f+g) = accumulate J e f + accumulate J e g := by
  funext z
  exact lintegral_add_left (hf.comp (isometry_point he z).continuous.measurable) _

omit [FiniteDimensional ℝ E] in
theorem accumulate_sup {f : ℕ → E → ℝ≥0∞} (he : ‖e‖ = 1)
    (hf : ∀ i, Measurable (f i)) (hs : Monotone f) :
    accumulate J e (fun x => ⨆ i, f i x) = fun z => ⨆ i, accumulate J e (f i) z := by
  funext z
  exact lintegral_iSup (f:=fun i t => f i (point e z t))
    (fun i => (hf i).comp (isometry_point he z).continuous.measurable)
    (fun _ _ h _ => hs h _)

theorem Oriented.disintegrate (h : Oriented k J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) {f : E → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (accumulate J e f) volume ∧
    (∫⁻ z, accumulate J e f z) = ∫⁻ x, f x ∂projected k J N e := by
  refine Measurable.ennreal_induction (motive:=fun g =>
    AEMeasurable (accumulate J e g) volume ∧
    (∫⁻ z, accumulate J e g z) = ∫⁻ x, g x ∂projected k J N e) ?_ ?_ ?_ hf
  · intro c T ht
    have ha := (h.covered.restrict inter_subset_right (ht.inter h.borel)).measurable hd he
    rw [accumulate_indicator he ht,lintegral_indicator ht,setLIntegral_const,
      h.projected_apply hd he ht,lintegral_const_mul'' c ha]
    exact ⟨aemeasurable_const.mul ha,rfl⟩
  · intro f g _ hf _ h₁ h₂
    rw [accumulate_add he hf]
    refine ⟨h₁.1.add h₂.1,?_⟩
    simp only [Pi.add_apply,lintegral_add_left' h₁.1,lintegral_add_left hf,h₁.2,h₂.2]
  · intro f hf hs ih
    rw [accumulate_sup he hf hs]
    refine ⟨AEMeasurable.iSup (fun i => (ih i).1),?_⟩
    have ht : ∀ᵐ z : Screen e ∂volume, Monotone (fun i => accumulate J e (f i) z) :=
      Eventually.of_forall fun _ _ _ hij => lintegral_mono fun _ => hs hij _
    rw [lintegral_iSup' (fun i => (ih i).1) ht,lintegral_iSup hf hs]
    exact iSup_congr fun i => (ih i).2

#print axioms Oriented.projected_apply
#print axioms accumulate_indicator
#print axioms accumulate_add
#print axioms accumulate_sup
#print axioms Oriented.disintegrate

end NonLocalLib.Kernel.Slicing
