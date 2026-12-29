module
public import NonLocalLib.Kernel.QuadraticBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical bounds for the stress and every moving average of it
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

/-- A uniform bound on the full ambient cost. A field with zero exterior
and a reversible reading admits this bound from its interior-start cost. -/
structure Bound (μ : Measure (Body d)) (f : ℝ → ℝ) (δ : ℕ → ℝ) (z : ℕ → Body d → V)
    (C : ℝ) : Prop where
  integrable : ∀ n, Integrable (costAt P f (δ n) (z n)) (μ.prod volume)
  upper : ∀ n, (∫ y, costAt P f (δ n) (z n) y ∂μ.prod volume) ≤ C

theorem bound_from_body (H : Potential f a b) (hs : P.reversible) (hU : MeasurableSet U)
    (hj : Measurable J) (hd : ∀ n, 0 < δ n) (hw : ∀ n, Measurable (z n))
    (hz : ∀ n x, x ∉ U → z n x = 0) (hM : 0 ≤ M)
    (h : ∀ n, P.potential U C J f (δ n) (z n) ≤ ENNReal.ofReal M) :
    Bound P (bondMeasure d C J) f δ z (2*M) := by
  have he (n) : P.potential univ C J f (δ n) (z n) ≤ ENNReal.ofReal (2*M) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    refine le_trans ?_ (mul_le_mul_right (h n) 2)
    rw [← P.bond_count hs hj H.measurable H.origin (hw n) hU (hz n)]
    exact le_self_add
  have hh := fun n => cost_bound P H (hd n) hj (hw n) (he n) (by positivity)
  simp only [Measure.restrict_univ] at hh
  exact ⟨fun n => (hh n).1,fun n => (hh n).2⟩

theorem quadratic_force (H : Law f p a b)
    (hd : ∀ n, 0 < δ n) (hw : ∀ n, Measurable (z n))
    (he : Bound P μ f δ z C) (n : ℕ) :
    Quadratic (μ.prod volume) (forceAt P p (δ n) (z n)) (4*a*C) :=
  quadratic_of_cost (force_meas P H (hw n) _).aestronglyMeasurable
    (he.integrable n) (he.upper n) (mul_nonneg (by norm_num) H.pos.le)
    (force_bound P H (hd n) (z n))

theorem quadratic_chain [SFinite μ] (H : Law f p a b)
    (hd : ∀ n, 0 < δ n) (hw : ∀ n, Measurable (z n))
    (he : Bound P μ f δ z C) (hm : 0 < m) (n : ℕ) :
    Quadratic (μ.prod volume) (chainAverage m (δ n) (forceAt P p (δ n) (z n))) (4*a*C) := by
  obtain ⟨hi,hb⟩ := chain_integral (he.integrable n) hm (δ n)
  refine quadratic_of_cost (chain_meas (force_meas P H (hw n) _) _ _).aestronglyMeasurable
    hi (hb.trans_le (he.upper n)) (mul_nonneg (by norm_num) H.pos.le) ?_
  intro y
  exact blend_square hm fun i _ => force_bound P H (hd n) (z n) (step (i*δ n) y)

#print axioms bound_from_body
#print axioms quadratic_force
#print axioms quadratic_chain

end NonLocalLib.Kernel.BondPassage
