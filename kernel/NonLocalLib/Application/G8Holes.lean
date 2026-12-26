module

public import NonLocalLib.Application.G8MinimumEquation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant extensions into small holes around the labels

Calder and Slepčev, arXiv:1810.04351v2, (42)–(43), PDF p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Set E} {γ ρ : E → ℝ}
  {ι : Type*} {p : ι → E} {g : ι → ℝ} {r : ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

/-- Impose the value almost everywhere on each open hole. -/
def fixed (p : ι → E) (g : ι → ℝ) (r : ℝ) : Set W.graph :=
  {x | ∀ i, ∀ᵐ z ∂m, dist z (p i) < r → x.val.1 z = g i}

omit [BorelSpace E] in
theorem closed_fixed (p : ι → E) (g : ι → ℝ) (r : ℝ) :
    IsClosed (W.fixed p g r) := by
  apply isClosed_of_closure_subset
  intro x hx' i
  obtain ⟨X,hX,hx⟩ := mem_closure_iff_seq_limit.mp hx'
  have ht : Tendsto (fun n => (X n).val.1) atTop (𝓝 x.val.1) :=
    (continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hx
  obtain ⟨φ,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr (fun n => hX (φ n) i)] with z hz he
  intro h
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (he n h).symm))

omit [BorelSpace E] in
theorem convex_fixed (p : ι → E) (g : ι → ℝ) (r : ℝ) :
    Convex ℝ (W.fixed p g r) := by
  intro x hx y hy c d _ _ he i
  filter_upwards [hx i,hy i,Lp.coeFn_smul c x.val.1,Lp.coeFn_smul d y.val.1,
    Lp.coeFn_add (c • x.val.1) (d • y.val.1)] with z hz ht h₁ h₂ h₃
  intro h
  change (c • x.val.1 + d • y.val.1 : 𝓥) z = g i
  rw [h₃,Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,hz h,ht h,← add_smul,he,one_smul]

variable [Nontrivial E] [μ.IsAddHaarMeasure]

theorem fixed_label {x : W.graph} (hr : 0 < r) (hx : x ∈ W.fixed p g r)
    (i : ι) (Z : W.Site (p i)) : W.evaluate Z x = g i := by
  let f := fun z => if dist z (p i) < r then g i else x.val.1 z
  apply W.plateau Z (f := f)
  · filter_upwards [hx i] with z hz
    unfold f
    split_ifs with h
    · exact hz h
    rfl
  filter_upwards [ball_mem_nhds (p i) hr] with z hz
  exact ite_eq_left (mem_ball.mp hz)

variable [Fintype ι]

omit [Nontrivial E] in
theorem fixed_exists (D : Region Ω) (h : W.collar p) (g : ι → ℝ) :
    ∃ r > 0, ∃ x : W.graph, x ∈ W.fixed p g r := by
  classical
  let _ : IsFiniteMeasure (μ.restrict Ω) :=
    isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have H (i : ι) : ∃ x : W.graph, ∃ f : E → ℝ, ⇑x.val.1 =ᵐ[m] f ∧
      ∀ j, ∀ᶠ z in 𝓝 (p j), f z = if i = j then 1 else 0 := by
    obtain ⟨f,hs,M,hm⟩ := h i
    have hc : ContDiff ℝ 1 (f : E → ℝ) := f.contDiff
    obtain ⟨x,hx⟩ := W.smooth_member D.isOpen.measurableSet D.bounded hc
      (K := M) (hm.mono fun _ h' hd => h' (annulus _ hd))
    refine ⟨x,f,hx,fun j => ?_⟩
    by_cases hij : i = j
    · subst j
      filter_upwards [ball_mem_nhds (p i) f.rIn_pos] with z hz
      rw [ite_eq_left rfl]
      exact f.one_of_mem_closedBall (ball_subset_closedBall hz)
    filter_upwards [((continuous_id.dist (continuous_const (y := p i))).tendsto (p j)).eventually
      (lt_mem_nhds (hs j hij))] with z hz
    rw [ite_eq_right hij]
    exact f.zero_of_le_dist (le_of_lt hz)
  choose x f hx hf using H
  let w := ∑ i, g i • x i
  have hz (j : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ᵐ z ∂m, dist z (p j) < r → w.val.1 z = g j := by
    obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp
      (Filter.eventually_all.mpr fun i => hf i j)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr
    have eq : w.val.1 = ∑ i, g i • (x i).val.1 := by
      simp [w, Prod.fst_sum]
    rw [eq]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => g i • (x i).val.1),
      ae_all_iff.mpr hx,ae_all_iff.mpr (fun i => Lp.coeFn_smul (g i) (x i).val.1)]
      with z hs he hsm
    intro hdist
    have hvals := hh (show z ∈ ball (p j) d from mem_ball.mpr (hdist.trans hr))
    change ∀ i, f i z = if i = j then 1 else 0 at hvals
    rw [hs,Finset.sum_apply]
    simp [hsm,he,hvals]
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,he⟩ := (hr.and (Filter.eventually_all.mpr hz)).exists
  exact ⟨r,hr,w,he⟩

omit [BorelSpace E] [μ.IsAddHaarMeasure] [Nontrivial E] [Fintype ι] in
theorem fixed_mono {s : ℝ} (hs : s ≤ r) : W.fixed p g r ⊆ W.fixed p g s := by
  intro x hx i
  filter_upwards [hx i] with z hz using fun h => hz (lt_of_lt_of_le h hs)

variable [Nonempty ι]

omit [Fintype ι] in
theorem minimum_fixed (D : Region Ω) (Z : ∀ i, W.Site (p i))
    (hr : 0 < r) (hne : (W.fixed p g r).Nonempty) :
    ∃! x : W.graph, x ∈ W.fixed p g r ∧
      ∀ y ∈ W.fixed p g r, W.cost x ≤ W.cost y := by
  classical
  let _ : CompleteSpace W.graph := W.closed.completeSpace_coe
  let P : W.graph →L[ℝ] 𝓕 :=
    (ContinuousLinearMap.snd ℝ 𝓥 𝓕).comp W.graph.subtypeL
  let i := Classical.arbitrary ι
  obtain ⟨K,_,HK⟩ := W.anchored_bound D (Z i)
  refine minimize (P := P) (C := K) hne (W.closed_fixed p g r) (W.convex_fixed p g r) ?_
  intro x hx y hy
  exact HK (x-y) (by rw [map_sub,W.fixed_label hr hx i,W.fixed_label hr hy i,sub_self])

end Scale

end NonLocalLib.Application.G8.Balls.Variational
