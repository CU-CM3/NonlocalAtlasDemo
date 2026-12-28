module

public import NonLocalLib.Application.A7Domain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Bounded sets and actual jump rates

Chasseigne, Chaves and Rossi (2006), equations (19) and (24).
Compactness is used only on differences of points in the closure.
A restriction of the ambient measure represents the space L¹(Ω).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}

abbrev Mass (U : Set X) := Lp ℝ 1 (volume.restrict U)

theorem restricted_rate (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (he : ∀ z, J (-z) = J z) :
    ∃ a : Jump.Rate X, (∀ x ∈ U, ∀ y ∈ U, a.k x y = J (x-y)) ∧
      ∀ x y, a.k x y = a.k y x := by
  let f : X × X → ℝ := fun z => J (z.1-z.2)
  have hf : Continuous f := hJ.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M,hM⟩ := (hb.isCompact_closure.prod hb.isCompact_closure).exists_bound_of_continuousOn
    hf.continuousOn
  let k := (U ×ˢ U).indicator f
  have hm : Measurable k := hf.measurable.indicator (hU.measurableSet.prod hU.measurableSet)
  have hk : ∀ x y : X, ‖k (x,y)‖ ≤ max M 0 := by
    intro x y
    by_cases h : (x,y) ∈ U ×ˢ U
    · rw [show k (x,y) = f (x,y) from indicator_of_mem h _]
      exact (hM (x,y) ⟨subset_closure h.1,subset_closure h.2⟩).trans (le_max_left _ _)
    rw [show k (x,y) = 0 from indicator_of_notMem h _,norm_zero]
    exact le_max_right _ _
  refine ⟨⟨fun x y => k (x,y),hm,_,hk⟩,fun x hx y hy => indicator_of_mem
    (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩) f,?_⟩
  intro x y
  change k (x,y) = k (y,x)
  have h : J (y-x) = J (x-y) := by rw [← neg_sub x y,he]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [k,hx,hy,f,h]

theorem finite_volume (hb : Bornology.IsBounded U) :
    IsFiniteMeasure (volume.restrict U) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := U))).trans_lt hb.isCompact_closure.measure_lt_top).ne

#print axioms restricted_rate

end NonLocalLib.Application.A7.Fifth
