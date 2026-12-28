module

public import NonLocalLib.Kernel.DegreeDensity
public import NonLocalLib.Kernel.DegreeFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The transported degrees have uniform two-sided bounds and an almost-everywhere limit -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set Module

/-- Bounds for the cell degrees after pulling them back by the transport.
The bounds for individual meshes need only hold eventually. -/
structure DegreeLimit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : ℕ → X → ℝ) (Q : X → ℝ) : Prop where
  current : ∀ n, Measurable (q n)
  fixed : Measurable Q
  limits : ∀ᵐ x ∂μ, Tendsto (fun n => q n x) atTop (𝓝 (Q x))
  bounds : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
    ∀ᶠ n in atTop, ∀ᵐ x ∂μ, q n x ∈ Icc b B

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure]
    {μ : Measure E} {η : ℝ → ℝ} {ρ : E → ℝ} {M r : ℝ}

variable [IsProbabilityMeasure μ] {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ}

theorem Density.transported (D : Density m μ ρ M) (h : Profile η)
    (hi : Integrable (fun z => η ‖z‖) m) (V : SmallBalls μ (finrank ℝ E))
    (S : Sampling μ ν ε) :
    DegreeLimit μ (fun n => degree η (ν n) (finrank ℝ E) (ε n) ∘ S.move n)
      (fun x => mass η m * ρ x) := by
  let d := finrank ℝ E
  obtain ⟨hq,hr,ho,hl,hu⟩ := h.scales d S.pos S.small S.rate
  have ha (n : ℕ) : 0 < innerRadius (S.offset n) (ε n) := by
    have := S.pos n
    have := slack_pos (S.offset n) (ε n)
    unfold innerRadius
    positivity
  have hb (n : ℕ) : 0 < outerRadius (S.offset n) (ε n) := by
    have := S.pos n
    have := slack_pos (S.offset n) (ε n)
    unfold outerRadius
    positivity
  have hh := ae_all_iff.mpr S.bound
  refine ⟨fun n => (h.measurable_degree _ _).comp (S.push n).measurable,
    measurable_const.mul D.measurable,?_,?_⟩
  · filter_upwards [D.interior,hh] with x hx hX
    have lo := hl.mul (D.interior_limit h hi ha hr hx)
    have up := hu.mul (D.interior_limit h hi hb ho hx)
    rw [one_mul] at lo up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [hq] with n hn
      exact (h.degree_sandwich d (S.pos n) (S.push n) (S.nonneg n) (S.bound n) hn (hX n)).1
    filter_upwards [hq] with n hn
    exact (h.degree_sandwich d (S.pos n) (S.push n) (S.nonneg n) (S.bound n) hn (hX n)).2
  obtain ⟨c,R,hc,hR,ht⟩ := V.lower h
  have hg : 0 ≤ mass η m := integral_nonneg fun _ => h.nonneg _
  have hM : 0 ≤ M := (D.nonneg 0).trans (D.bound 0)
  refine ⟨c/2,2*(M*mass η m)+1,by positivity,by positivity,?_⟩
  filter_upwards [hq,hr.eventually (gt_mem_nhds hR),
    hl.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hu.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn hr' hl' hu'
  filter_upwards [ht,S.bound n] with x hx hy
  obtain ⟨a,b⟩ := h.degree_sandwich d (S.pos n) (S.push n) (S.nonneg n) (S.bound n) hn hy
  have hq' := hx _ (ha n) hr'.le
  have hc' := D.ceiling h hi (hb n) x
  refine ⟨le_trans ?_ a,b.trans ?_⟩
  · rw [show c/2=(1/2)*c by ring]
    exact mul_le_mul hl'.le hq' hc.le (by linarith only [hl'])
  have hv : 0 ≤ upper η d (S.offset n) (ε n) :=
    div_nonneg (pow_nonneg (div_nonneg (hb n).le (S.pos n).le) _) hn.le
  exact le_trans (mul_le_mul_of_nonneg_left hc' hv)
    (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hu'.le (by positivity)) zero_le_one)

#print axioms Density.transported
end NonLocalLib.Kernel.RadialGraph
