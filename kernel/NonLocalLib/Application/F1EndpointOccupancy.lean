module

public import NonLocalLib.Application.F1EndpointEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound for the measure of separating pairs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cover {U V : Set E} (hU : a ≤ D.μ.real U) (hV : D.μ.real V ≤ b) :
    a-b ≤ D.μ.real (U \ V) := by
  have m : U ⊆ U \ V ∪ V := by
    intro x hx
    exact (or_iff_not_imp_left.mpr (by intro h;by_contra e;exact h ⟨hx,e⟩))
  linarith [(measureReal_mono (μ := D.μ) m).trans (measureReal_union_le _ _)]

theorem occupancy {U V : Set E} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (ha : a ≤ D.μ.real U) (hb : D.μ.real V ≤ b)
    (ht : t ∈ Icc (0:ℝ) 1) (he : b ≤ t^(finrank ℝ E)) (hc : 0 ≤ c)
    {g : E × E → ℝ} (hi : Integrable g D.pairs) (hn : ∀ u, 0 ≤ g u)
    (sep : ∀ x ∈ U, ∀ y ∉ V, ‖x-y‖ ≤ t*D.diameter → c ≤ g (x,y)) :
    a*((t^(finrank ℝ E)-b)*c) ≤ ∫ u, g u ∂D.pairs := by
  unfold pairs at hi ⊢
  rw [integral_prod _ hi]
  let z := (t^(finrank ℝ E)-b)*c
  have m := (integrable_const (μ := D.μ) z).indicator hU
  have l : a*z ≤ ∫ x, U.indicator (fun _ => z) x ∂D.μ := by
    rw [integral_indicator hU,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ha (mul_nonneg (sub_nonneg.mpr he) hc)
  refine l.trans (integral_mono_ae m hi.integral_prod_left ?_)
  filter_upwards [D.support,hi.prod_right_ae] with x hx ix
  by_cases e : x ∈ U
  · rw [indicator_of_mem e]
    let S := closedBall x (t*D.diameter) \ V
    have hs : MeasurableSet S := measurableSet_closedBall.diff hV
    have w := cover (D.near hx ht) hb
    have j : z ≤ ∫ y, S.indicator (fun _ => c) y ∂D.μ := by
      rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right w hc
    refine j.trans (integral_mono ((integrable_const _).indicator hs) ix ?_)
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact sep x e y hy.2 (by rw [norm_sub_rev,← dist_eq_norm];exact hy.1)
    rw [indicator_of_notMem hy]
    exact hn _
  rw [indicator_of_notMem e]
  exact integral_nonneg (fun _ => hn _)

end Region

end NonLocalLib.Application.F1.Endpoint
