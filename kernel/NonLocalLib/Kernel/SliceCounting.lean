module
public import NonLocalLib.Kernel.SliceObservationBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting interior and exterior centers separately for a reversible bond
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

/-- The horizon is unchanged. Only bonds with both endpoints in U are kept. -/
def Projection.paired (U : Set (Body d)) (C : ℝ) (J f : ℝ → ℝ) (ε : ℝ)
    (w : Body d → V) :=
  ∫⁻ ξ in ball (0:Body d) 1, ∫⁻ x in U,
    U.indicator (fun _ => P.density C J f ε w (ξ,x)) (x+ε • ξ)

theorem Projection.fold_edge (hs : P.reversible) (hj : Measurable J) (hf : Measurable f)
    (h₀ : f 0 = 0) (hw : Measurable w) (hU : MeasurableSet U) (hz : ∀ x ∉ U, w x = 0)
    (ξ : Body d) (ε C : ℝ) :
    let F := P.density C J f ε w
    (∫⁻ x, F (ξ,x)) + (∫⁻ x in U, U.indicator (fun _ => F (ξ,x)) (x+ε • ξ)) =
      (∫⁻ x in U, F (ξ,x)) + ∫⁻ x in U, F (-ξ,x) := by
  intro F
  let g (t : Body d) := U.indicator (fun x => F (t,x))
  have hm : Measurable (fun x => F (ξ,x)) :=
    (P.meas_density hj hf hw C ε).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (g ξ) := hm.indicator hU
  have he (t : Body d) : (∫⁻ x in U, F (t,x)) = ∫⁻ x, g t x :=
    (lintegral_indicator hU _).symm
  rw [he,he,← lintegral_add_right_eq_self (g (-ξ)) (ε • ξ),← lintegral_add_left hg,
    ← lintegral_indicator hU,← lintegral_add_left hm]
  apply lintegral_congr
  intro x
  unfold g
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    by_cases hy : x+ε • ξ ∈ U
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      exact congrArg (_ + ·) (P.reverse_density hs _ _ _ _ _ _ _).symm
    rw [indicator_of_notMem hy,indicator_of_notMem hy]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,add_zero,zero_add]
  by_cases hy : x+ε • ξ ∈ U
  · rw [indicator_of_mem hy]
    exact (P.reverse_density hs _ _ _ _ _ _ _).symm
  rw [indicator_of_notMem hy]
  simp [F,Projection.density,hz _ hx,hz _ hy,P.zero,h₀]

theorem Projection.bond_count (hs : P.reversible) (hj : Measurable J) (hf : Measurable f)
    (h₀ : f 0 = 0) (hw : Measurable w) (hU : MeasurableSet U) (hz : ∀ x ∉ U, w x = 0)
    (ε C : ℝ) :
    P.potential univ C J f ε w + P.paired U C J f ε w = 2 * P.potential U C J f ε w := by
  rw [P.position_first hj hf hw,P.position_first hj hf hw,two_mul,paired]
  simp only [Measure.restrict_univ]
  let F := P.density C J f ε w
  let L (ξ : Body d) := ∫⁻ x in U, F (ξ,x)
  have hm : Measurable L := (P.meas_density hj hf hw C ε).lintegral_prod_right'
  have ha : Measurable (fun ξ => ∫⁻ x, F (ξ,x)) :=
    (P.meas_density hj hf hw C ε).lintegral_prod_right'
  rw [← lintegral_add_left ha]
  trans ∫⁻ ξ in ball (0:Body d) 1, L ξ + L (-ξ)
  · exact lintegral_congr fun ξ => P.fold_edge hs hj hf h₀ hw hU hz ξ ε C
  rw [lintegral_add_left hm,reflected_ball]

#print axioms Projection.fold_edge
#print axioms Projection.bond_count

end NonLocalLib.Kernel.SliceLimit
