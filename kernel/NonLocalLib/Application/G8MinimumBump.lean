module

public import NonLocalLib.Application.G8MinimumProjection
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding a smooth plateau through a controlled annulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

theorem smooth_member [IsFiniteMeasure (μ.restrict Ω)]
    (hmΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {K : ℝ} (hk : ∀ᵐ x ∂m, fderiv ℝ f x ≠ 0 → ‖W.w x‖ ≤ K) :
    ∃ x : W.graph, ⇑x.val.1 =ᵐ[m] f := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hc := hf.continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hv : MemLp f 2 m := MemLp.of_bound hf.continuous.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hmΩ
      fun x hx => hC x (subset_closure hx))
  let A := (InnerProductSpace.toDual ℝ E).symm
  let g := fun x => W.w x • A (fderiv ℝ f x)
  have hg : MemLp g 2 m := by
    have hgm : AEStronglyMeasurable g m :=
      W.meas.smul ((A.continuous.comp hc).aestronglyMeasurable)
    apply MemLp.of_bound hgm (|K| * |M|)
    filter_upwards [hk,ae_restrict_mem hmΩ] with x hx h
    unfold g
    by_cases he : fderiv ℝ f x = 0
    · rw [he,map_zero,smul_zero,norm_zero]; positivity
    rw [norm_smul,LinearIsometryEquiv.norm_map]
    exact mul_le_mul ((hx he).trans (le_abs_self K))
      ((hM x (subset_closure h)).trans (le_abs_self M)) (norm_nonneg _) (abs_nonneg _)
  let G := hg.toLp g
  let v := hv.toLp f
  have he : ⇑(W.gradient G) =ᵐ[m] fderiv ℝ f := by
    have he' : ⇑G =ᵐ[m] g := hg.coeFn_toLp
    filter_upwards [W.coe G,he',W.bound] with x hx hy he
    rw [hx,hy]
    unfold g A
    rw [map_smul,LinearIsometryEquiv.apply_symm_apply,inv_smul_smul₀ (W.pos.trans_le he).ne']
  have hm : (v,W.gradient G) ∈ smoothPairs m := ⟨f,hf,hv.coeFn_toLp,he⟩
  have hh : (v,G) ∈ W.graph := (smoothPairs m).le_topologicalClosure hm
  exact ⟨⟨(v,G),hh⟩,hv.coeFn_toLp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flat_deriv {f : E → ℝ} {x : E} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f y = c) : fderiv ℝ f x = 0 := by
  have he : f =ᶠ[𝓝 x] Function.const E c := h
  rw [he.fderiv_eq,fderiv_const]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem annulus (b : ContDiffBump z) {x : E} (h : fderiv ℝ b x ≠ 0) :
    b.rIn ≤ dist x z ∧ dist x z ≤ b.rOut := by
  constructor
  · by_contra! hx
    apply h
    apply flat_deriv (c := 1)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
    exact b.one_of_mem_closedBall (ball_subset_closedBall hy)
  by_contra! hx
  apply h
  apply flat_deriv (c := 0)
  filter_upwards [((continuous_id.dist (continuous_const (y := z))).tendsto x).eventually
    (lt_mem_nhds hx)] with y hy
  exact b.zero_of_le_dist (le_of_lt hy)

end Scale

end NonLocalLib.Application.G8.Balls.Variational
