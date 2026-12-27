module

public import NonLocalLib.Application.G8MaxPrinciple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clipping with slack preserves the Sobolev trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

variable [Nontrivial E] {l h : ℝ}

theorem clip_trace [IsFiniteMeasure (μ.restrict Ω)] (W : Scale μ Ω)
    (Z : W.Site z) (x : W.graph) (hl : l ≤ h)
    (he : ⇑x.val.1 =ᵐ[m] u) (hc : ContinuousAt u z) (hu : u z ∈ Ioo l h) :
    Balls.trace μ (Saturation.clip l h x.val.1) z = Balls.trace μ x.val.1 z := by
  apply Tendsto.limUnder_eq
  apply (W.tendsto_mean Z x).congr'
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (hc (isOpen_Ioo.mem_nhds hu))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr Z.localWeight.positive))]
    with t ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show t < min r Z.R from ht)
  have hs := Z.localWeight.subset h₂.le
  unfold mean
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae_restrict_of_subset hs he,
    ae_restrict_of_ae_restrict_of_subset hs (Saturation.coe_clip l h x.val.1)]
    with y hy hy₁ hy₂
  rw [hy₂,hy₁]
  exact ((Saturation.fixed_iff l h _ hl).mpr (Ioo_subset_Icc_self
    (hi (ball_subset_ball h₁.le hy)))).symm

theorem clip_minimum [Nonempty ι] (W : Scale μ Ω)
    (d : Region Ω) (Z : ∀ i, W.Site (p₀ i)) (hZ : W.collar p₀) (hl : l ≤ h)
    (x : W.graph) (hx : ∀ i, W.evaluate (Z i) x = g i)
    (hm : ∀ y : W.graph, (∀ i, W.evaluate (Z i) y = g i) → W.cost x ≤ W.cost y)
    (he : ⇑x.val.1 =ᵐ[m] u) (hc : ContinuousOn u Ω)
    (hp : ∀ i, p₀ i ∈ Ω) (hg : ∀ i, u (p₀ i) ∈ Ioo l h) :
    ∀ᵐ z ∂m, u z ∈ Icc l h := by
  let _ : IsFiniteMeasure (μ.restrict Ω) :=
    isFiniteMeasure_restrict.mpr d.bounded.measure_lt_top.ne
  let y : W.graph := ⟨_,W.contracted x l h⟩
  have hy (i) : W.evaluate (Z i) y = g i := by
    refine Eq.trans ?_ (hx i)
    exact clip_trace W (Z i) x hl he (hc.continuousAt (d.isOpen.mem_nhds (hp i))) (hg i)
  have ht : W.cost y ≤ W.cost x := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (W.contract_cost x l h) 2) (by norm_num)
  have hyx : y = x := (W.attained d Z hZ g).unique
    ⟨hy,fun v hv => ht.trans (hm v hv)⟩ ⟨hx,hm⟩
  have hv : ⇑y.val.1 =ᵐ[m] (fun z => Saturation.clamp l h (x.val.1 z)) :=
    Saturation.coe_clip l h x.val.1
  rw [hyx] at hv
  filter_upwards [hv,he] with z hz hz'
  rw [← hz']
  exact (Saturation.fixed_iff l h _ hl).mp hz.symm

end NonLocalLib.Application.G8.WeightedEq
