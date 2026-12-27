module

public import NonLocalLib.Application.B7FlowAction
public import NonLocalLib.Application.B7Cancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Realization of the time-dependent form on the zero-exterior graph

The split form uses the symmetric energy and the absolutely integrable skew term.
No absolute integrability of an unsymmetrized singular kernel is presumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}


theorem inject (d : Data E ℝ) : Function.Injective d.state := by
  intro u v he
  have hf : d.field u = d.field v := by
    apply Lp.ext
    exact (d.field_eq u).trans (he ▸ (d.field_eq v).symm)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hn := d.norm_eq (u-v)
  rw [map_sub,map_sub,he,hf,sub_self,sub_self,norm_zero,norm_zero] at hn
  nlinarith only [hn]

theorem state_le (u : d.space) : ‖d.state u‖ ≤ ‖u‖ := by
  nlinarith only [d.norm_eq u,sq_nonneg ‖d.field u‖,norm_nonneg u]

theorem field_le (u : d.space) : ‖d.field u‖ ≤ ‖u‖ := by
  nlinarith only [d.norm_eq u,sq_nonneg ‖d.state u‖,norm_nonneg u]

def energy (b : Coefficient E) (d : Data E ℝ) (t : ℝ) (u v : d.space) :=
  1/2 * (∫ z, b.w t z * elastic d (d.state u) (d.state v) z ∂ν) +
    ∫ z, b.w t z * skew d (d.state u) (d.state v) z ∂ν

variable (b : Coefficient E) (h : Comparison d C D)

def spatial (b : Coefficient E) (h : Comparison d C D) (t : ℝ) : d.space →L[ℝ] d.space :=
  (1/2 : ℝ) • (adjoint d.field).comp ((b.mult t).comp d.field) +
    (adjoint ((projection h).comp d.state)).comp ((b.mult t).comp (line h))

theorem spatial_pair (t : ℝ) (u v : d.space) :
    ⟪spatial b h t u,v⟫ = 1/2*⟪b.mult t (d.field u), d.field v⟫ +
      ⟪b.mult t (line h u),projection h (d.state v)⟫ := by
  rw [spatial,add_apply,smul_apply,inner_add_left,real_inner_smul_left,
    comp_apply,comp_apply,adjoint_inner_left,comp_apply,comp_apply,adjoint_inner_left,comp_apply]

theorem spatial_energy (hk : ∀ z, 0 ≤ d.k z) (t : ℝ) (u v : d.space) :
    ⟪spatial b h t u,v⟫ = energy b d t u v := by
  rw [spatial_pair,b.pair t _ _ (elastic_eq hk u v),b.pair t _ _ (skew_eq h u v)]
  rfl

theorem spatial_strong (g : ℝ → d.space) (hg : StronglyMeasurable g) :
    StronglyMeasurable fun t => spatial b h t (g t) := by
  exact (stronglyMeasurable_const.smul ((adjoint d.field).continuous.comp_stronglyMeasurable
    (b.strong (d.field.continuous.comp_stronglyMeasurable hg)))).add
    ((adjoint ((projection h).comp d.state)).continuous.comp_stronglyMeasurable
      (b.strong ((line h).continuous.comp_stronglyMeasurable hg)))

end NonLocalLib.Application.B7.Flow
