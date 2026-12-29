module
public import NonLocalLib.Kernel.BorelMask
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing a bounded test identity to measurable subsets without a density choice
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A B : Set E} {u v : E → ℝ}
variable {L K : (E → ℝ) → ℝ}

/-- Sequential continuity on the bounded class of interior tests. -/
def Passes (D : Set E) (L : (E → ℝ) → ℝ) : Prop :=
  ∀ (u : E → ℝ) (v : ℕ → E → ℝ), (∀ n, Interior D (v n)) →
    (∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) →
      Tendsto (fun n => L (v n)) atTop (𝓝 (L u))

theorem Passes.add (h : Passes D L) (g : Passes D K) :
    Passes D (fun f => L f + K f) :=
  fun u v hv ht => (h u v hv ht).add (g u v hv ht)

theorem Passes.sub (h : Passes D L) (g : Passes D K) :
    Passes D (fun f => L f - K f) :=
  fun u v hv ht => (h u v hv ht).sub (g u v hv ht)

theorem Passes.scale (h : Passes D L) (c : ℝ) :
    Passes D (fun f => c * L f) :=
  fun u v hv ht => tendsto_const_nhds.mul (h u v hv ht)

theorem Passes.ext (h : Passes D L) (g : Passes D K)
    (he : ∀ v : E → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ D →
      (∀ x, v x ∈ Icc 0 1) → L v = K v) (hu : Interior D u) : L u = K u := by
  induction hu with
  | test u hd hc hs hb => exact he u hd hc hs hb
  | limit u v hv ht ih =>
    exact tendsto_nhds_unique ((h u v hv ht).congr' (Eventually.of_forall ih)) (g u v hv ht)

variable [MeasurableSpace E] [BorelSpace E]

theorem finite_pass (D : Set E) (μ : Measure E) [IsFiniteMeasure μ] :
    Passes D (fun u => ∫ x, u x ∂μ) := by
  intro u v hv ht
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hv n).measurable.aestronglyMeasurable) (integrable_const _)
    _ (Eventually.of_forall ht)
  intro n
  filter_upwards with x
  rw [Real.norm_of_nonneg ((hv n).bound x).1]
  exact ((hv n).bound x).2

theorem weighted_pass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℝ} {p : X → E} (D : Set E) (ha : Integrable a μ) (hp : Measurable p) :
    Passes D (fun u => ∫ x, a x * u (p x) ∂μ) := by
  intro u v hv ht
  apply tendsto_integral_of_dominated_convergence (fun x => ‖a x‖)
    (fun n => ha.1.mul ((hv n).measurable.comp hp).aestronglyMeasurable)
    ha.norm _ (Eventually.of_forall fun x => tendsto_const_nhds.mul (ht (p x)))
  intro n
  filter_upwards with x
  change ‖a x * v n (p x)‖ ≤ ‖a x‖
  rw [norm_mul,Real.norm_of_nonneg ((hv n).bound _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) ((hv n).bound _).2

#print axioms Passes.add
#print axioms Passes.sub
#print axioms Passes.scale
#print axioms Passes.ext
#print axioms finite_pass
#print axioms weighted_pass

end NonLocalLib.Kernel.Slicing
