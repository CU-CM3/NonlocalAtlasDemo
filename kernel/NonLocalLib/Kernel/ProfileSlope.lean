module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
public import NonLocalLib.Kernel.ProfileThreshold
public import NonLocalLib.Kernel.ProfileEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact limiting slope of the essential supremum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

variable {f : X → ℝ} {t ε B : ℝ}

theorem Leading.height_limit (h : Leading d u q) (hm : BoundedAt u)
    (hl : ∀ᵐ x ∂μ, 0 ≤ d x) (hf : ∀ᵐ x ∂μ, f x = d x*q x)
    (hb : B ∈ covers μ f) :
    Tendsto (fun s => height μ (⇑(u s))/s) atTop (𝓝 (edge μ d f)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    let ε := (edge μ d f - c)/2
    have he : 0 < ε := half_pos (sub_pos.mpr hc)
    filter_upwards [eventually_gt_atTop 0,h ε he] with s hs hr
    obtain ⟨M,hM,hv⟩ := hm s hs.le
    have ha : edge μ d f - ε ≤ height μ (⇑(u s))/s := by
      rw [le_div_iff₀ hs]
      refine le_csInf ⟨M,hM,hv⟩ (fun b h' => ?_)
      rw [← le_div_iff₀ hs,sub_le_iff_le_add]
      exact below_edge hs he.le hl hf hr h'
    exact lt_of_lt_of_le (by unfold ε; linarith) ha
  intro c hc
  have hne : (levels μ d f).Nonempty :=
    ⟨B,hb.1,1,one_pos,hb.2.mono fun _ hx _ => hx⟩
  obtain ⟨r,⟨hr,δ,hδ,hh⟩,hrc⟩ := exists_lt_of_csInf_lt hne hc
  let ε := (c-r)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hrc)
  filter_upwards [eventually_gt_atTop 0,h (ε/2) (half_pos he),
    eventually_ge_atTop (B/δ/(ε/2))] with s hs hh' ht
  apply lt_of_le_of_lt (b:=r+ε) _ (by unfold ε; linarith)
  rw [div_le_iff₀ hs]
  apply height_le
  refine ⟨by positivity,?_⟩
  filter_upwards [hh,hh',hl,hf,hb.2] with x hx hy hz h₀ h₁
  have hp := cut_point (z:=q x) hz hs.le
  have hv := abs_sub_le (u s x) ((1-exp (-d x*s))*q x) 0
  rw [sub_zero,sub_zero] at hv
  apply hv.trans
  by_cases h' : d x ≤ δ
  · rw [← h₀] at hp
    linarith [hp.1.trans (mul_le_mul_of_nonneg_left (hx h') hs.le),mul_nonneg he.le hs.le]
  have hj : |q x| ≤ B/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    rw [h₀,abs_mul,abs_of_nonneg hz] at h₁
    exact (mul_le_mul_of_nonneg_right (le_of_not_ge h') (abs_nonneg _)).trans h₁
  linarith [hp.2.1.trans (hj.trans ((div_le_iff₀ (half_pos he)).mp ht)),mul_nonneg hr hs.le]

theorem Acts.height_limit [IsFiniteMeasure μ] (h : Acts k d A)
    (hl : ∀ᵐ x ∂μ, 0 ≤ d x) (hq : A q = 0) (hm : BoundedAt u) (hr : Leading d u q) :
    Tendsto (fun s => height μ (⇑(u s))/s) atTop (𝓝 (edge μ d (spread k q))) :=
  hr.height_limit hm hl ((h.mode hq).mono fun _ hx => hx.symm)
    (B:=SquareOrder.ceiling μ k*‖q‖)
    ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _),Eventually.of_forall (row_estimate k q)⟩

end NonLocalLib.Kernel.ProfileFlow
