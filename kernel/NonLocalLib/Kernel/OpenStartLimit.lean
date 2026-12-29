module
public import NonLocalLib.Kernel.SlicePartialLimit
public import NonLocalLib.Kernel.SliceExhaustion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior starts over an increasing open cover
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {D : Set ℝ} {u f : ℝ → ℝ} {a b M A B : ℝ}
variable {O : ℕ → Set ℝ} {s : ℕ → ℝ}

theorem test_inside_later (ho : ∀ n, IsOpen (O n)) (hm : Monotone O)
    (hd : D ⊆ ⋃ n, O n) (q : Test D) : ∀ᶠ n in atTop, tsupport q.φ ⊆ O n := by
  obtain ⟨t,ht⟩ := q.compact.elim_finite_subcover O ho (q.inside.trans hd)
  obtain ⟨N,hN⟩ := t.finite_toSet.bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨h,y⟩ := mem_iUnion.mp hi
  exact hm ((hN h).trans hn) y

theorem action_inside (H : Potential f a b) (ho : ∀ n, IsOpen (O n))
    (hm : Monotone O) (hx : ∀ n, O n ⊆ D) (hD : D ⊆ Ioo A B)
    (hs : ∀ n, 0 < s n) (hu : Measurable u) (i : ℕ) :
    liminf (fun n => ENNReal.ofReal (action (O i) f (s n) u)) atTop ≤
      liminf (fun n => ENNReal.ofReal (action (O n) f (s n) u)) atTop := by
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  apply ENNReal.ofReal_le_ofReal
  exact integral_mono_measure (Measure.restrict_mono_set _ (hm hn))
    (.of_forall (H.rate_pos (hs n) u)) ((integrable_indicator_iff (ho n).measurableSet).mp
      (H.integrable (hs n) (ho n).measurableSet ((hx n).trans hD) hu))

#print axioms test_inside_later
#print axioms action_inside

end NonLocalLib.Kernel.SliceLimit
