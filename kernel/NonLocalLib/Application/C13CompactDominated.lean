module

public import NonLocalLib.Application.C13CompactPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local strong convergence for bounded sections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem bounded_limit {F : ℕ → X → ℝ} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hp : 0 < p) (h : ∀ i, InP p (F i)) (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 0))
    (hb : ∀ i x, ‖F i x‖ ≤ B) :
    Tendsto (fun i => size p (S.indicator (F i))) atTop (𝓝 0) := by
  have hi (i) := (h i).indicator hS.nullMeasurableSet
  let G := fun i x => ‖S.indicator (F i) x‖ ^ p
  have bound : Integrable (S.indicator (fun _ => B^p)) :=
    (integrableOn_const hfin).integrable_indicator hS
  have m (i) : AEStronglyMeasurable (G i) volume :=
    ((mem_iff hp (hi i).aestronglyMeasurable).mp (hi i)).1
  have le (i) : ∀ᵐ x ∂volume, ‖G i x‖ ≤ S.indicator (fun _ => B^p) x := by
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp only [G,indicator_of_mem hx,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hb i x) hp.le
    simp [G,hx,Real.zero_rpow hp.ne']
  have lim : ∀ᵐ x ∂volume, Tendsto (fun i => G i x) atTop (𝓝 0) := by
    filter_upwards with x
    by_cases hx : x ∈ S
    · simpa only [G,Function.comp_def,indicator_of_mem hx,norm_zero,Real.zero_rpow hp.ne'] using
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp (ht x).norm
    simp [G,hx,Real.zero_rpow hp.ne']
  have h₁ := tendsto_integral_of_dominated_convergence _ m bound le lim
  rw [integral_zero] at h₁
  have h₂ : Tendsto (fun i => (∫ x, G i x)^p⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow (inv_ne_zero hp.ne')] using
      (Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).continuousAt.tendsto.comp h₁
  refine h₂.congr' (Eventually.of_forall fun i => ?_)
  exact (size_moment hp (hi i)).symm

end NonLocalLib.Application.C13.Compact
