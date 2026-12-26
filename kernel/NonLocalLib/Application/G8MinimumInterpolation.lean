module

public import NonLocalLib.Application.G8MinimumBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary values at the finite interior label set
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

variable [Nontrivial E] [μ.IsAddHaarMeasure] {z : E}

theorem plateau (Z : W.Site z) {x : W.graph} {c : ℝ} {f : E → ℝ}
    (he : ⇑x.val.1 =ᵐ[m] f) (hf : ∀ᶠ y in 𝓝 z, f y = c) :
    W.evaluate Z x = c := by
  apply tendsto_nhds_unique (W.tendsto_mean Z x)
  apply tendsto_const_nhds.congr'
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Z.localWeight.positive)] with r hr hs hR
  have hsub := Z.localWeight.subset (mem_Iio.mp hR).le
  have hj : ⇑x.val.1 =ᵐ[μ.restrict (ball z r)] (fun _ => c) := by
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem measurableSet_ball] with y he' hy
    exact he'.trans (h (ball_subset_ball (mem_Iio.mp hs).le hy))
  rw [mean,integral_congr_ae hj,setIntegral_const,smul_eq_mul]
  have hp := (Balls.pos μ z (mem_Ioi.mp hr)).ne'
  field_simp

variable {ι : Type*} [Fintype ι] {p : ι → E}

def collar (p : ι → E) :=
  ∀ i, ∃ b : ContDiffBump (p i), (∀ j, i ≠ j → b.rOut < dist (p j) (p i)) ∧
    ∃ K : ℝ, ∀ᵐ x ∂m, b.rIn ≤ dist x (p i) ∧ dist x (p i) ≤ b.rOut → ‖W.w x‖ ≤ K

theorem interpolate (D : Region Ω) (Z : ∀ i, W.Site (p i)) (h : W.collar p) (b : ι → ℝ) :
    ∃ x : W.graph, ∀ i, W.evaluate (Z i) x = b i := by
  classical
  let _ : IsFiniteMeasure (μ.restrict Ω) :=
    isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have H (i : ι) : ∃ x : W.graph, ∀ j, W.evaluate (Z j) x = if i = j then 1 else 0 := by
    obtain ⟨f,hs,M,hm⟩ := h i
    have hc : ContDiff ℝ 1 (f : E → ℝ) := f.contDiff
    obtain ⟨x,hx⟩ := W.smooth_member D.isOpen.measurableSet D.bounded hc
      (K := M) (hm.mono fun _ h' hd => h' (annulus _ hd))
    refine ⟨x,fun j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply W.plateau (Z i) hx
      filter_upwards [ball_mem_nhds (p i) f.rIn_pos] with y hy
      exact f.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [ite_eq_right hij]
    apply W.plateau (Z j) hx
    filter_upwards [((continuous_id.dist (continuous_const (y := p i))).tendsto (p j)).eventually
      (lt_mem_nhds (hs j hij))] with y hy
    exact f.zero_of_le_dist (le_of_lt hy)
  choose x hx using H
  refine ⟨∑ i, b i • x i,fun j => ?_⟩
  simp [map_sum,map_smul,hx]

end Scale

end NonLocalLib.Application.G8.Balls.Variational
