module

public import NonLocalLib.Application.I6FifthAxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laplace equation for finite products of coordinate sine waves
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Axes
variable (E : Axes d) (k : Fin d → ℤ)

def partialWave (S : Finset (Fin d)) (f : Field d) :=
  (∀ x, f.u x = ∏ i ∈ S, Real.sin (k i * E.angle i x)) ∧
  (∀ i ∈ S, ∀ x, curvature f (frame d i) x = -(k i * E.freq i)^2 * f.u x) ∧
  (∀ i ∉ S, ∀ x, slope f (frame d i) x = 0 ∧ curvature f (frame d i) x = 0)

theorem partial_insert {S : Finset (Fin d)} {f : Field d} {i : Fin d}
    (hi : i ∉ S) (hf : E.partialWave k S f) :
    E.partialWave k (insert i S) (product (E.wave k i) f) := by
  refine ⟨fun x => ?_, fun j hj x => ?_, fun j hj x => ?_⟩
  · change (E.wave k i).u x * f.u x = _
    rw [Finset.prod_insert hi,hf.1 x,E.wave_value]
  · rw [curvature_product]
    change _ = _ * ((E.wave k i).u x * f.u x)
    by_cases he : i = j
    · subst j
      rw [E.wave_diag,(hf.2.2 i hi x).1,(hf.2.2 i hi x).2]
      ring
    have hj' := (Finset.mem_insert.mp hj).resolve_left (Ne.symm he)
    rw [(E.wave_off k he x).1,(E.wave_off k he x).2,hf.2.1 j hj' x]
    ring
  have he : i ≠ j := fun h => hj (Finset.mem_insert.mpr (Or.inl h.symm))
  have hj' : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
  rw [slope_product,curvature_product,(E.wave_off k he x).1,(E.wave_off k he x).2,
    (hf.2.2 j hj' x).1,(hf.2.2 j hj' x).2]
  simp

theorem partial_exists (S : Finset (Fin d)) : ∃ f : Field d, E.partialWave k S f := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨unitField d,?_⟩
    simp [partialWave,unitField,slope,curvature]
  | @insert i S hi ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,E.partial_insert k hi hf⟩

theorem diagonal :
    ∃ f : Field d, f.u = E.atom k ∧ ∀ x, lap f x = -E.eigen k * f.u x := by
  obtain ⟨f,hf⟩ := E.partial_exists k Finset.univ
  refine ⟨f,funext hf.1,fun x => ?_⟩
  rw [lap,eigen,← Finset.sum_neg_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => hf.2.1 i hi x

#print axioms diagonal

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
