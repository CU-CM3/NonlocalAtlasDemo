module

public import NonLocalLib.Application.P10FurtherAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation in duality for two bounded generators
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}

open NonLocalLib.Kernel.LinearEvolution

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

theorem prop_vector (A : W →L[ℝ] W) (u : W) (t : ℝ) :
    HasDerivAt (fun s => prop A s u) (A (prop A t u)) t := by
  have h := (prop_deriv A t).clm_apply (hasDerivAt_const t u)
  rw [map_zero,add_zero] at h
  exact h

theorem prop_dual (L : W →L[ℝ] Z →L[ℝ] ℝ) (A : W →L[ℝ] W) (B : Z →L[ℝ] Z)
    (had : ∀ x y, L (A x) y = L x (B y)) (u : W) (v : Z) (t : ℝ) :
    L (prop A t u) v = L u (prop B t v) := by
  let f := fun s => L (prop A s u) (prop B (t-s) v)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have ha := L.hasFDerivAt.comp_hasDerivAt s (prop_vector A u s)
    have hb := (prop_vector B v (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    have h := ha.clm_apply hb
    simp only [Function.comp_def,neg_one_smul,
      map_neg,had,add_neg_cancel] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [f,sub_self,sub_zero,prop_zero] using h

end NonLocalLib.Application.P10.Periodic
