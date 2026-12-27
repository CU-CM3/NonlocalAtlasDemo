module

public import NonLocalLib.Application.F1EndpointHeights
public import NonLocalLib.Application.F1EndpointCapacity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy budget for monotone level truncations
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
variable {u : ℕ → ℝ}
open Finset

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem kernel_band (h : Monotone u) (hp : 1 ≤ p) (s : ℝ) (f : E → ℝ) (k : ℕ) (x : E × E) :
    kernel s p (slab f u k) x ≤ kernel s p f x := by
  unfold kernel raw slab
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
    (one_height _ _ _ _ (h (Nat.le_succ _))) (zero_le_one.trans hp)) (by positivity)

theorem FiniteEnergy.truncate (e : D.FiniteEnergy s p f) (h : Monotone u)
    (hp : 1 ≤ p) (k : ℕ) : D.FiniteEnergy s p (slab f u k) := by
  have hf := e.measurable
  have g : Measurable (slab f u k) := by unfold slab band;fun_prop
  refine ⟨g,e.finite.mono_nonneg ?_ (Eventually.of_forall (kernel_nn _ _ _))
    (Eventually.of_forall (kernel_band h hp _ _ _))⟩
  unfold kernel raw
  exact Measurable.aestronglyMeasurable (by fun_prop)

theorem FiniteEnergy.sum_le (e : D.FiniteEnergy s p f) (h : Monotone u)
    (hp : 1 ≤ p) (n : ℕ) :
    ∑ k ∈ range n, D.energy s p (slab f u k) ≤ D.energy s p f := by
  have j (k : ℕ) (_ : k ∈ range n) := (e.truncate h hp k).finite
  unfold energy
  rw [← integral_finsetSum _ j]
  apply integral_mono (integrable_finsetSum _ j) e.finite
  intro x
  simp only [kernel,raw,slab,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_height h hp _ _ _) (by positivity)

theorem discharge (g : Orders (finrank ℝ E) s p) (e : D.FiniteEnergy s p f)
    (h : Levels D.μ f u) (k : ℕ) :
    mass k ^ ratio (finrank ℝ E) s p * (u (k+1)-u k)^p ≤
      D.constant*(1-s)*D.energy s p (slab f u k) := by
  have hf := e.measurable
  have hu := h.lower (k+1)
  rw [mass_next] at hu
  have ha : mass k / 4 ≤ D.μ.real {x | u (k+1) ≤ f x} := by linarith
  have l := h.mono (Nat.le_succ k)
  refine capacity g (e.truncate h.mono g.one k)
    (measurableSet_le measurable_const hf) (measurableSet_lt measurable_const hf)
    ⟨mass_pos k,mass_le k⟩ ha (h.upper k) (sub_nonneg.mpr l) ?_
  intro x hx y hy
  rw [slab,slab,band_high l hx,band_low l (le_of_not_gt hy),sub_zero,abs_of_nonneg (sub_nonneg.mpr l)]

end Region

end NonLocalLib.Application.F1.Endpoint
