module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8AdjointDescent
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · Energy and the exterior condition also hold at the endpoints
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : X × X → ℝ} {Ω : Set X} {T : ℝ} {x : Space μ} {u w : ℝ → Space μ}

theorem Strong.every (hu : Strong Ω k T x u) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    (ht : 0 < T) (hx : x ∈ domain μ Ω k) :
    ∃ B, ∀ t ∈ Icc 0 T, u t ∈ domain μ Ω k ∧ energy k (u t) ≤ B := by
  obtain ⟨v,q,_,hv,_,_,hq,he⟩ := hu
  have hf : eLpNormEssSup q (clock T) < ⊤ := by
    simpa only [eLpNorm_exponent_top hq.aestronglyMeasurable] using hq.eLpNorm_lt_top
  obtain ⟨K,hK⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hf
  let B := max (energy k x) ((K:ℝ)^2)
  let S := {y ∈ domain μ Ω k | energy k y ≤ B}
  have hs : S.Nonempty := ⟨x,hx,le_max_left _ _⟩
  have hc : IsClosed S := by
    apply IsSeqClosed.isClosed
    exact fun _ _ h h' => closed_limit Ω hm hk h' tendsto_const_nhds h
  have ha : AbsolutelyContinuousOnInterval u 0 T := by
    simpa using hv.translate ht.le (h := 0) (by simp) (by simp)
  have ht' := ha.continuousOn
  rw [uIcc_of_le ht.le] at ht'
  have hb : (fun t => infDist (u t) S) =ᵐ[volume.restrict (Icc 0 T)] fun _ => 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h₁ : ∀ᵐ t ∂clock T, ‖q t‖₊ ≤ K := hK
    filter_upwards [h₁,he] with t h₁ h₂
    apply infDist_zero_of_mem
    refine ⟨(graph_iff hm hk).mpr ⟨q t,h₂.1⟩,le_trans ?_ (le_max_right _ _)⟩
    have hi := identify hk h₂.1 h₂.1
    rw [real_inner_self_eq_norm_sq] at hi
    have hh : energy k (u t) = ‖q t‖^2 := by
      rw [hi]
      simp only [form,energy,product,integrand,sq]
    rw [hh]
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖q t‖ ≤ (K:ℝ) from h₁) _
  have ho := Measure.eqOn_Icc_of_ae_eq volume ht.ne hb ((continuous_infDist_pt S).comp_continuousOn ht')
    continuousOn_const
  exact ⟨B,fun t h => (hc.mem_iff_infDist_zero hs).mpr (ho h)⟩

#print axioms Strong.every

end NonLocalLib.Application.B8.Adjoint
