module

public import NonLocalLib.Application.E6JetsLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Convergence of traces from convergence of physical gradients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

open Spectral

theorem boundary_limit {a : ℕ → SumTest E} {Z : Layer.Dir E hσ}
    (ha : Tendsto (fun n => intoClosure (Layer.realSum E hσ) (a n)) atTop (𝓝 Z)) :
    ∃ W : Sobolev E hσ, Tendsto (fun n => intoClosure (fourierMap E hσ) (traceSum E (a n)))
      atTop (𝓝 W) := by
  apply cauchySeq_tendsto_of_complete
  have hp := Real.sqrt_pos.mpr (Column.cost_pos hσ)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq _ (mul_pos hp hε)
  refine ⟨N,?_⟩
  intro n hn m hm
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_of_le_of_lt ?_ (hN n hn m hm)
  have h := Layer.lift_bound (0:Sobolev E hσ) (a n - a m)
  rw [map_zero,sub_zero,sub_zero,map_sub,map_sub,map_sub] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h

def Gradient (hσ : σ ∈ Ioo (0:ℝ) 2) (F : E × ℝ → ℝ) (Z : Layer.Dir E hσ) :=
  ∀ i, ⇑(read i Z.val) =ᵐ[cylinder E] physical σ F (basis E i)

theorem smooth_field (hσ : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ Z : Layer.Dir E hσ, Z.val ∈ ((smoothSpace E).map (Layer.realSum E hσ)).topologicalClosure ∧
      Gradient hσ F Z ∧ Clock.HasTrace Z (fun x => F (x,0)) := by
  obtain ⟨R,hR,a,e,hsm,he,hn,hs,hb⟩ := global_bound hd hk
  choose V hv ht using fun i => component_limit hσ hR hd he hn hs hb i
  obtain ⟨B,hB,ht'⟩ := field_limit (A := fun n => Layer.realSum E hσ (a n)) ht
  have hz : B ∈ Layer.Dir E hσ :=
    mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨a n,rfl⟩,ht'⟩
  let Z : Layer.Dir E hσ := ⟨B,hz⟩
  have ha : Tendsto (fun n => intoClosure (Layer.realSum E hσ) (a n)) atTop (𝓝 Z) :=
    tendsto_subtype_rng.mpr ht'
  obtain ⟨W,hw⟩ := boundary_limit ha
  refine ⟨Z,mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨a n,hsm n,rfl⟩,ht'⟩,?_,W,⟨a,ha,hw⟩,?_,fun n => traceSum E (a n),fun _ => 0,hw,?_⟩
  · intro i
    change ⇑(read i B) =ᵐ[cylinder E] _
    rw [hB]
    exact hv i
  · exact (hd.continuous.comp (continuous_id.prodMk continuous_const)).measurable
  refine Eventually.of_forall fun x => ?_
  have hl : Tendsto (fun n => jetSum E (a n) (x,0)) atTop (𝓝 (jet F (x,0))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n _) he)
  simp only [sum_boundary,add_zero]
  exact (continuous_fst.tendsto (jet F (x,0))).comp hl

#print axioms smooth_field

end Jets

end NonLocalLib.Application.E6Continue
