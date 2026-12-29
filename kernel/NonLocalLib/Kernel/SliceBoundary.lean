module
public import NonLocalLib.Kernel.SliceChord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inward flux with oriented projected surface measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}

/-- The incoming value minus the outgoing value, zero on missed and
degenerate chords. The transverse variable carries Euclidean volume. -/
def inward (K : Set E) (e : E) (f : E → ℝ) (z : Screen e) : ℝ :=
  f (point e z (sInf (chord K e z))) - f (point e z (sSup (chord K e z)))

theorem inward_congr (he : ‖e‖ = 1) (hk : IsCompact K) {f g : E → ℝ}
    (h : EqOn f g (frontier K)) (z : Screen e) :
    inward K e f z = inward K e g z := by
  rcases (chord K e z).eq_empty_or_nonempty with hn|hn
  · simp [inward,hn]
  obtain ⟨ha,hb⟩ := endpoints he hk z hn
  rw [inward,inward,h ha,h hb]

def along (e : E) (f g : E → ℝ) : Prop :=
  ∀ z : Screen e, ∀ t : ℝ, HasDerivAt (fun r => f (point e z r)) (g (point e z t)) t

theorem chord_integral (he : ‖e‖ = 1) (hk : IsCompact K) (hc : Convex ℝ K)
    {f g : E → ℝ} (hd : along e f g) (z : Screen e)
    (hi : Integrable (fun t => K.indicator g (point e z t)) volume) :
    (∫ t, K.indicator g (point e z t)) = -inward K e f z := by
  have hind : (fun t => K.indicator g (point e z t)) =
      (chord K e z).indicator (fun t => g (point e z t)) := by
    ext t
    by_cases ht : point e z t ∈ K
    · rw [indicator_of_mem ht,indicator_of_mem (show t ∈ chord K e z from ht)]
    rw [indicator_of_notMem ht,indicator_of_notMem (show t ∉ chord K e z from ht)]
  rw [hind] at hi ⊢
  rcases (chord K e z).eq_empty_or_nonempty with hn|hn
  · simp [hn,inward]
  have heq := whole_chord he hk hc z hn
  have hp := compact_chord he hk z
  have hab := csInf_le hp.bddBelow (hp.sSup_mem hn)
  rw [integrable_indicator_iff hp.measurableSet,heq] at hi
  have hit := (intervalIntegrable_iff_integrableOn_Icc_of_le (f:=fun t => g (point e z t)) hab).mpr hi
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (point e z t)) (fun t _ => hd z t) hit
  rw [intervalIntegral.integral_of_le hab] at h
  rw [integral_indicator hp.measurableSet,heq,integral_Icc_eq_integral_Ioc,h,inward,neg_sub]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The integral of a scalar against the inward component of surface
measure, in projection coordinates on the hyperplane orthogonal to e. -/
def component (K : Set E) (e : E) (f : E → ℝ) : ℝ :=
  ∫ z : Screen e, inward K e f z

theorem projected_flux (he : ‖e‖ = 1) (hk : IsCompact K) (hc : Convex ℝ K)
    {f g : E → ℝ} (hd : along e f g) (hi : IntegrableOn g K volume) :
    (∫ x in K, g x) = -component K e f := by
  have h := (integrable_indicator_iff hk.measurableSet).mpr hi
  rw [← integral_indicator hk.measurableSet,split_integral he h,component,← integral_neg]
  exact integral_congr_ae ((split_integrable he h).prod_left_ae.mono
    fun z hz => chord_integral he hk hc hd z hz)

#print axioms inward_congr
#print axioms chord_integral
#print axioms projected_flux

end NonLocalLib.Kernel.Slicing
