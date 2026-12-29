module
public import NonLocalLib.Application.P19TraceMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Recover the true projected jump measure including its sign on every Borel subset
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

def crackMass (T : TraceCarrier k U w) := (surface k (Body d)).restrict T.set

theorem MatchesOne.singular_reading (hm : MatchesOne T e)
    (hd : d = k+1) (he : ‖e‖ = 1) (F : SectionsFor U w e) (A : Set (Body d)) :
    ∀ᵐ z : Screen e ∂volume, F.reading z (window U (A ∩ T.set)) =
      lineIntegral T.set e (A.indicator (T.read e)) z := by
  have h0 : volume (A ∩ T.set) = 0 := measure_mono_null inter_subset_right (T.null hd)
  filter_upwards [F.singular he h0,hm.atoms F] with z hz ht
  rw [hz,lineIntegral,fiber,← integral_indicator (show MeasurableSet (chord T.set e z)
    from T.charts.borel.preimage (isometry_point he z).continuous.measurable)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases hj : t ∈ chord T.set e z
  · rw [indicator_of_mem hj,ht t hj,window_eq _ _ (T.inside hj)]
    have hy : point e z t ∈ T.set := hj
    by_cases hh : point e z t ∈ A <;> simp [hy,hh]
  rw [indicator_of_notMem hj,NonLocalLib.Kernel.Slicing.window,indicator_of_notMem
    (show point e z t ∉ U ∩ (A ∩ T.set) from fun h => hj h.2.2),mul_zero]

theorem MatchesOne.formula (hm : MatchesOne T e) (h : BD U w) (ho : IsOpen U)
    (hd : d = k+1) (he : ‖e‖ = 1) (F : SectionsFor U w e) (hA : MeasurableSet A) :
    h.entry e e (A ∩ T.set) = ∫ x in A, ⟪T.jump x,e⟫ * ⟪T.normal x,e⟫ ∂crackMass T := by
  have hq : Module.finrank ℝ (Body d) = k+1 := by simpa [Body] using hd
  have hi := hm.read_integrable F hd he
  have hh := T.charts.signed hq he ((T.read_measurable e).indicator hA) (hi.indicator hA)
  rw [(h.disintegrate ho he F (hA.inter T.charts.borel)).2,
    integral_congr_ae (hm.singular_reading hd he F A),hh.2,crackMass,← integral_indicator hA]
  have hm' (a : Body d → ℝ) : A.indicator a = fun x => a x * A.indicator (fun _ => (1:ℝ)) x := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hm' (T.read e),hm' (fun x => ⟪T.jump x,e⟫ * ⟪T.normal x,e⟫)]
  exact sign_test T.charts.normal _ _ _ _ _

#print axioms MatchesOne.singular_reading
#print axioms MatchesOne.formula

end NonLocalLib.Application.P19.BoundedDeformation
