module

public import NonLocalLib.Application.G5Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, pullback and TL¹ convergence

A near-optimal coupling controls the discrepancy under the chosen transport. This converts the discrete pullback estimates into both inequalities in TL¹.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical
open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E} {C : Set E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem linear_modulus (hC : IsCompact C) (g : BoundedContinuousFunction E ℝ)
    {α : ℝ} (ha : 0 < α) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ α + K * dist x y := by
  obtain ⟨δ,hd,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous g.continuous.continuousOn)
    α ha
  refine ⟨2*‖g‖/δ,by positivity,fun x hx y hy => ?_⟩
  by_cases h : dist x y < δ
  · have hi := hw x hx y hy h
    rw [dist_eq_norm] at hi
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact hi.le
  · apply le_add_of_nonneg_of_le ha.le
    refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ 2*‖g‖ := by linarith only [g.norm_coe_le_norm x,g.norm_coe_le_norm y]
      _ = (2*‖g‖/δ)*δ := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (not_lt.mp h) (by positivity)

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pull_one {X : Type*} [MeasurableSpace X] {ξ : Measure X} [IsFiniteMeasure ν]
    {f : X → E} (hm : MeasurePreserving f ξ ν)
    (hu : MemLp u (↑(1:ℕ)) ν) (hv : MemLp v (↑(1:ℕ)) ν) :
    error ξ 1 (u ∘ f) (v ∘ f) = error ν 1 u v := by
  have hi := (hu.sub hv).integrable_norm_pow'.aestronglyMeasurable
  rw [← hm.map_eq] at hi
  unfold error
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable hi).symm

theorem positions_one (p : Joining μ ν) [IsProbabilityMeasure μ]
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C) :
    Integrable (fun z => dist z.1 z.2) p.law := by
  have := p.prob
  obtain ⟨B,_,hb⟩ := (Metric.isBounded_iff_exists_ge 1).mp hc.isBounded
  refine Integrable.of_bound (measurable_fst.dist measurable_snd
    |>.aestronglyMeasurable) B ?_
  filter_upwards [pull_in p.first hc.measurableSet hμ,pull_in p.second hc.measurableSet hν]
    with z h1 h2
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  exact hb h1 h2

theorem plan_comparison (p : Joining μ ν) [IsProbabilityMeasure μ]
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    {g : E → ℝ} (hu : MemLp g (↑(1:ℕ)) μ) (hv : MemLp g (↑(1:ℕ)) ν)
    {α K : ℝ} (hm : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ α + K * dist x y) :
    error p.law 1 (g ∘ Prod.fst) (g ∘ Prod.snd) ≤ α + K * location p := by
  have := p.prob
  have hi := (positions_one p hc hμ hν).const_mul K
  have hj := ((hu.comp_measurePreserving p.first).sub
    (hv.comp_measurePreserving p.second)).integrable_norm_pow'
  have hb : error p.law 1 (g ∘ Prod.fst) (g ∘ Prod.snd) ≤
      ∫ z, α + K * dist z.1 z.2 ∂p.law := by
    refine integral_mono_ae hj ((integrable_const _).add hi) ?_
    filter_upwards [pull_in p.first hc.measurableSet hμ,pull_in p.second hc.measurableSet hν]
      with z h1 h2
    change ‖g z.1 - g z.2‖^1 ≤ α + K * dist z.1 z.2
    rw [pow_one]
    exact hm _ h1 _ h2
  simpa [integral_add (integrable_const _) hi,integral_const_mul,location] using hb

#print axioms linear_modulus
#print axioms pull_one
#print axioms positions_one
#print axioms plan_comparison

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical
open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E} {C : Set E}

section Plan
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem plan_pull_bound (ht : MeasurePreserving T μ ν)
    (hu : MemLp u (↑(1:ℕ)) μ) (hv : MemLp v (↑(1:ℕ)) ν)
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    (g : BoundedContinuousFunction E ℝ) {α K : ℝ} (ha : 0 < α) (hk : 0 ≤ K)
    (hm : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ α + K * dist x y)
    (hg : error μ 1 u g ≤ α) (hd : error μ 1 (g ∘ T) g ≤ α)
    (hp : tlOne μ ν u v < α / (K+1)) :
    error μ 1 (v ∘ T) u ≤ 40 * α := by
  have : Nonempty (Joining μ ν) := ⟨graphPlan ht⟩
  obtain ⟨p,hp'⟩ := (ciInf_lt_iff (plan_floor μ ν u v)).mp hp
  have := p.prob
  have hq := (lt_div_iff₀ (by positivity : 0 < K+1)).mp hp'
  have hpn : 0 ≤ location p := integral_nonneg fun _ => dist_nonneg
  have hpe : 0 ≤ error p.law 1 (u ∘ Prod.fst) (v ∘ Prod.snd) := error_pos
  have hq' : K*location p + error p.law 1 (v ∘ Prod.snd) (u ∘ Prod.fst) ≤ α := by
    rw [NonLocalLib.Kernel.CellAverage.reverse]
    unfold cost at hq
    linarith only [hpn,mul_nonneg hpe hk,hq]
  have h1 : MemLp (⇑g) (↑(1:ℕ)) μ := test_mem 1 g measurable_id
  have h2 : MemLp (⇑g) (↑(1:ℕ)) ν := test_mem 1 g measurable_id
  have hm' := plan_comparison p hc hμ hν h1 h2 hm
  have h3 := error_bound (hu.comp_measurePreserving p.first)
    (h1.comp_measurePreserving p.first) (h2.comp_measurePreserving p.second)
  rw [pull_one p.first hu h1] at h3
  have h4 := error_bound (hv.comp_measurePreserving p.second)
    (hu.comp_measurePreserving p.first) (h2.comp_measurePreserving p.second)
  rw [pull_one p.second hv h2] at h4
  have h5 := error_bound (hv.comp_measurePreserving ht) (h2.comp_measurePreserving ht) hu
  rw [pull_one ht hv h2] at h5
  have h6 := error_bound (h2.comp_measurePreserving ht) h1 hu
  rw [NonLocalLib.Kernel.CellAverage.reverse (u:=⇑g) (v:=u)] at h6
  have hw : 0 ≤ error p.law 1 (v ∘ Prod.snd) (u ∘ Prod.fst) := error_pos
  linarith only [ha,hq',hm',h3,h4,h5,h6,hg,hd,hw]
end Plan

section Sequences
variable {v : ℕ → E → ℝ} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)] {ε : ℕ → ℝ}
    {F : ℕ → (E → ℝ) → ℝ}

    {G : (E → ℝ) → ℝ≥0∞}

theorem tl_one_iff (S : Sampling μ ν ε) (hc : IsCompact C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ k, ∀ᵐ x ∂ν k, x ∈ C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : MemLp u (↑(1:ℕ)) μ) :
    Tendsto (fun n => tlOne μ (ν (φ n)) u (v n)) atTop (𝓝 0) ↔
    Tendsto (fun n => error μ 1 (v n ∘ S.move (φ n)) u) atTop (𝓝 0) := by
  refine ⟨fun he => ?_,tl_of_pull S hφ hu⟩
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  let α := δ/50
  have ha : 0 < α := by unfold α; positivity
  have hx : MemLp u (ENNReal.ofReal ((1:ℕ):ℝ)) μ := by simpa using hu
  obtain ⟨g,hg,_⟩ := hx.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) ha
  simp only [Real.rpow_natCast] at hg
  obtain ⟨K,hk,hm⟩ := linear_modulus hc g ha
  have ht := NonLocalLib.Kernel.CellAverage.test_limit (by decide : 1 ≤ (1:ℕ)) g (fun n => (S.push n).measurable) S.stagnates
  have hb : 0 < α/(K+1) := by positivity
  filter_upwards [he.eventually (gt_mem_nhds hb),
    (ht.comp hφ.tendsto_atTop).eventually (gt_mem_nhds ha)] with n h1 h2
  have hv : MemLp (v n) (↑(1:ℕ)) (ν (φ n)) := by simpa using (S.finite_mem (φ n) (v n)).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg error_pos]
  exact (plan_pull_bound (S.push (φ n)) hu hv hc hμ (hν _) g ha hk hm hg h2.le h1).trans_lt
    (by unfold α; linarith)

structure TLlimitOne (μ : Measure E) (ν : ℕ → Measure E)
    (F : ℕ → (E → ℝ) → ℝ) (G : (E → ℝ) → ℝ≥0∞) : Prop where
  below : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (u : E → ℝ) (v : ℕ → E → ℝ),
    MemLp u 1 μ → Tendsto (fun n => tlOne μ (ν (φ n)) u (v n)) atTop (𝓝 0) →
    G u ≤ liminf (fun n => ENNReal.ofReal (F (φ n) (v n))) atTop
  recover : ∀ u : E → ℝ, MemLp u 1 μ → ∃ v : ℕ → E → ℝ,
    Tendsto (fun n => tlOne μ (ν n) u (v n)) atTop (𝓝 0) ∧
    limsup (fun n => ENNReal.ofReal (F n (v n))) atTop ≤ G u

theorem to_limit_one {S : Sampling μ ν ε} (hc : IsCompact C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ k, ∀ᵐ x ∂ν k, x ∈ C)
    (H : SampleLimit 1 S F G) : TLlimitOne μ ν F G := by
  constructor
  · intro φ hφ u v hu ht
    have hu' : MemLp u (↑(1:ℕ)) μ := by simpa using hu
    exact H.below φ hφ u v hu' (fun n => by simpa using (S.finite_mem (φ n) (v n)).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2))
      ((tl_one_iff S hc hμ hν hφ hu').mp ht)
  intro u hu
  have hu' : MemLp u (↑(1:ℕ)) μ := by simpa using hu
  obtain ⟨v,_,ht,he⟩ := H.recover u hu'
  exact ⟨v,tl_of_pull S strictMono_id hu' (v:=v) ht,he⟩

end Sequences

#print axioms plan_pull_bound
#print axioms tl_one_iff
#print axioms to_limit_one

end NonLocalLib.Application.G5.Variation
