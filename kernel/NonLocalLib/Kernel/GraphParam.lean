module

public import NonLocalLib.Kernel.GraphContinuity
public import NonLocalLib.Kernel.JumpLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Parametric representations on the half-line

A representation starts at time zero, runs continuously through
the whole completed graph in its time and segment order, and can
pause. The order uses one common interpolation fraction for all
coordinates. This is the strong multivariate M1 convention.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

structure Param (x : ℝ → E) (time : ℝ → ℝ) (value : ℝ → E) : Prop where
  time_cont : ContinuousOn time (Ici 0)
  value_cont : ContinuousOn value (Ici 0)
  mono : MonotoneOn time (Ici 0)
  zero : time 0 = 0
  ordered : ∃ g : ℝ → ℝ, (∀ p ≥ 0, g p ∈ Icc (0:ℝ) 1 ∧ value p = node x (time p) (g p)) ∧
    ∀ p ≥ 0, ∀ q ≥ p, time p = time q → g p ≤ g q
  onto : ∀ u ≥ 0, ∀ r ∈ Icc (0:ℝ) 1, ∃ p ≥ 0, time p = u ∧ value p = node x u r

theorem Stretch.param (z : Stretch) (hx : IsCadlag x) (hc : z.Covers x) :
    Param x z.time (z.lift x) :=
  ⟨z.continuous.continuousOn,z.continuous_lift hx hc,z.mono.monotoneOn _,z.zero,
    ⟨z.part,fun _ hp => ⟨z.part_mem hp,rfl⟩,fun _ hp _ hq => z.part_order hp hq⟩,
    fun _ hu _ hr => z.onto hc hu hr⟩

variable {τ : ℝ ≃o ℝ}

omit [NormedSpace ℝ E] in
theorem retimed_before (hy : IsCadlag y) (hτ : τ 0 = 0) (u : ℝ) :
    before (y ∘ τ) u = before y (τ u) := by
  have h : Tendsto τ (𝓝[<] u) (𝓝[<] τ u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(τ.continuous.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact τ.strictMono ht
  have he : leftLim (y ∘ τ) u = leftLim y (τ u) :=
    leftLim_eq_of_tendsto ((hy.tendsto_nhdsLT_leftLim _).comp h)
  have hm : 0 < τ u ↔ 0 < u := by rw [← hτ,τ.lt_iff_lt,hτ]
  simp only [before,hm,he,comp_apply]

theorem retimed_node (hy : IsCadlag y) (hτ : τ 0 = 0) (u r : ℝ) :
    node (y ∘ τ) u r = node y (τ u) r := by
  rw [node,node,retimed_before hy hτ]
  rfl

theorem Param.retime {f : ℝ → ℝ} {g : ℝ → E} (hy : IsCadlag y)
    (hτ : τ 0 = 0) (p : Param (y ∘ τ) f g) : Param y (τ ∘ f) g := by
  refine ⟨τ.continuous.comp_continuousOn p.time_cont,p.value_cont,
    fun a ha b hb hab => τ.monotone (p.mono ha hb hab),by rw [comp_apply,p.zero,hτ],?_,?_⟩
  · obtain ⟨w,hw,he⟩ := p.ordered
    refine ⟨w,fun s hs => ⟨(hw s hs).1,?_⟩,fun a ha b hb h => he a ha b hb (τ.injective h)⟩
    exact (hw s hs).2.trans (retimed_node hy hτ _ _)
  intro u hu r hr
  have h : 0 ≤ τ.symm u := τ.le_symm_apply.mpr (hτ.trans_le hu)
  obtain ⟨v,hv,hvv,h'⟩ := p.onto _ h _ hr
  rw [retimed_node hy hτ,τ.apply_symm_apply] at h'
  exact ⟨v,hv,by rw [comp_apply,hvv,τ.apply_symm_apply],h'⟩

#print axioms Stretch.param
#print axioms Param.retime

end NonLocalLib.Kernel.Skorokhod
