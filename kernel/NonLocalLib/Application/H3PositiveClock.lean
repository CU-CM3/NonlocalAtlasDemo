module

public import NonLocalLib.Kernel.StableAtoms
public import NonLocalLib.Application.H3FifthLaw
public import NonLocalLib.Application.H3FifthCountVersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Stable clock law and absence of atoms

The order is between zero and one. At any positive duration the increment law is the duration to the reciprocal order times the unit law. Only the independence across the cut at time one is needed here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ}

/-- The positive strictly stable subordinator from (2.3) and (2.6),
restricted to the path and distribution properties used below. -/
structure Law (P : Measure Ω) (U : Ω → ℝ → ℝ) (β : ℝ) : Prop where
  order : β ∈ Ioo (0:ℝ) 1
  eval : ∀ t ≥ 0, Measurable (fun ω => U ω t)
  paths : ∀ᵐ ω ∂P, U ω 0 = 0 ∧ MonotoneOn (U ω) (Ici 0) ∧
    ∀ t ≥ 0, ContinuousWithinAt (U ω) (Ici t) t
  positive : ∀ᵐ ω ∂P, 0 < U ω 1
  increments : ∀ s t : ℝ, 0 ≤ s → s < t → IdentDistrib
    (fun ω => U ω t-U ω s) (fun ω => (t-s)^(1/β)*U ω 1) P P
  split : IndepFun (fun ω => U ω 1) (fun ω => U ω 2 - U ω 1) P

namespace Law
variable (c : Law P U β)

include c

omit [IsProbabilityMeasure P] in
theorem exponent : 1 < 1/β := (one_lt_div c.order.1).mpr c.order.2

omit [IsProbabilityMeasure P] in
theorem at_time {t : ℝ} (ht : 0 < t) :
    IdentDistrib (fun ω => U ω t) (fun ω => t^(1/β)*U ω 1) P P := by
  have h := c.increments 0 t le_rfl ht
  rw [sub_zero] at h
  apply IdentDistrib.trans _ h
  apply IdentDistrib.of_ae_eq (c.eval _ ht.le).aemeasurable
  filter_upwards [c.paths] with ω hω
  rw [hω.1,sub_zero]

theorem unit_atom (x : ℝ) : P.map (fun ω => U ω 1) {x} = 0 := by
  let X := fun ω => U ω 1
  let Y := fun ω => U ω 2-U ω 1
  let μ := P.map X
  have hx : Measurable X := c.eval 1 zero_le_one
  have hy : Measurable Y := (c.eval 2 zero_le_two).sub hx
  have hyx : P.map Y = μ := by
    simpa only [Y,μ,X,show (2:ℝ)-1 = 1 by norm_num,Real.one_rpow,one_mul]
      using (c.increments 1 2 zero_le_one one_lt_two).map_eq
  have hr : 2 < (2:ℝ)^(1/β) :=
    (Real.rpow_one 2).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two c.exponent)
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hx MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have e : P.map (fun ω => (X ω,Y ω)) = μ.prod μ := by
    rw [c.split.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,hyx]
  apply StableAtoms.diffuse hr _ _ x
  · exact (ae_map_iff hx.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr c.positive
  intro a
  have hm : MeasurableSet {z : ℝ × ℝ | z.1+z.2 = (2:ℝ)^(1/β)*a} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  change μ {a} = μ.prod μ _
  rw [← e,Measure.map_apply (hx.prodMk hy) hm,Measure.map_apply hx (measurableSet_singleton a)]
  have h := (c.at_time two_pos).measure_mem_eq (measurableSet_singleton ((2:ℝ)^(1/β)*a))
  simpa only [Set.preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,X,Y,add_sub_cancel,mul_right_inj' (zero_lt_two.trans hr).ne']
    using h.symm

#print axioms unit_atom

end Law

end NonLocalLib.Application.H3.Clock
