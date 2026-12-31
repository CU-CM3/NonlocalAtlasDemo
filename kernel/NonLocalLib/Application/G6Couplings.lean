module

public import NonLocalLib.Application.G6NormalizedLimit
public import NonLocalLib.Kernel.MatchLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, the transport metric on square integrable functions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E}

structure Joining (μ ν : Measure E) where
  law : Measure (E × E)
  first : MeasurePreserving Prod.fst law μ
  second : MeasurePreserving Prod.snd law ν

def Joining.space (p : Joining μ ν) := ∫ z, dist z.1 z.2 ^ 2 ∂p.law

def Joining.cost (p : Joining μ ν) (u v : E → ℝ) :=
  p.space + error p.law 2 (u ∘ Prod.fst) (v ∘ Prod.snd)

/-- G6 (2.7), written with the two summands integrated separately.
Both are integrable for bounded locations and L² data. -/
def tl (μ ν : Measure E) (u v : E → ℝ) :=
  ⨅ p : Joining μ ν, Real.sqrt (p.cost u v)

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Joining.prob (p : Joining μ ν) [IsProbabilityMeasure μ] : IsProbabilityMeasure p.law := by
  constructor
  simpa using p.first.measure_preimage (MeasurableSet.univ.nullMeasurableSet)

def graphPlan (h : MeasurePreserving T μ ν) : Joining μ ν where
  law := μ.map (fun x => (x,T x))
  first := ⟨measurable_fst,by
    rw [Measure.map_map measurable_fst (show Measurable (fun x => (x,T x)) from
      measurable_id.prodMk h.measurable)]
    exact Measure.map_id⟩
  second := ⟨measurable_snd,by
    rw [Measure.map_map measurable_snd (show Measurable (fun x => (x,T x)) from
      measurable_id.prodMk h.measurable)]
    exact h.map_eq⟩

omit [BorelSpace E] [SecondCountableTopology E] in
theorem plan_floor (μ ν : Measure E) (u v : E → ℝ) :
    BddBelow (Set.range fun p : Joining μ ν => Real.sqrt (p.cost u v)) :=
  ⟨0,forall_mem_range.mpr fun _ => Real.sqrt_nonneg _⟩

theorem plan_cost [IsProbabilityMeasure μ] (h : MeasurePreserving T μ ν) (hu : MemLp u (↑(2:ℕ)) μ)
    (hv : MemLp v (↑(2:ℕ)) ν) :
    (graphPlan h).cost u v =
      (∫ x, dist x (T x)^2 ∂μ) + error μ 2 (v ∘ T) u := by
  let p := graphPlan h
  have m : Measurable (fun x => (x,T x)) := measurable_id.prodMk h.measurable
  have := p.prob
  have h1 := (hu.comp_measurePreserving p.first).sub (hv.comp_measurePreserving p.second)
  have h2 := h1.integrable_norm_pow'.aestronglyMeasurable
  have ea : p.space = ∫ x, dist x (T x)^2 ∂μ :=
    integral_map m.aemeasurable (measurable_fst.dist measurable_snd |>.pow_const 2
      |>.aestronglyMeasurable)
  unfold Joining.cost
  rw [ea,NonLocalLib.Kernel.CellAverage.reverse (u:=v ∘ T)]
  exact congrArg (_ + ·) (integral_map m.aemeasurable h2)

theorem tl_le (h : MeasurePreserving T μ ν) (hu : MemLp u (↑(2:ℕ)) μ)
    (hv : MemLp v (↑(2:ℕ)) ν) {δ : ℝ} (hb : ∀ᵐ x ∂μ, dist x (T x) ≤ δ)
    [IsProbabilityMeasure μ] :
    0 ≤ tl μ ν u v ∧ tl μ ν u v ≤ Real.sqrt (δ^2 + error μ 2 (v ∘ T) u) := by
  have : Nonempty (Joining μ ν) := ⟨graphPlan h⟩
  refine ⟨le_ciInf fun _ => Real.sqrt_nonneg _, (ciInf_le (plan_floor μ ν u v)
    (graphPlan h)).trans (Real.sqrt_le_sqrt ?_)⟩
  rw [plan_cost h hu hv]
  refine add_le_add ?_ le_rfl
  have hM : Measurable (fun x => dist x (T x)^2) := (measurable_id.dist h.measurable).pow_const _
  have hx : ∀ᵐ x ∂μ, dist x (T x)^2 ≤ δ^2 := hb.mono fun _ hy => pow_le_pow_left₀ dist_nonneg hy 2
  have hi := Integrable.of_bound hM.aestronglyMeasurable (δ^2)
    (hx.mono fun _ hz => by simpa [Real.norm_eq_abs,sq_abs,abs_pow] using hz)
  simpa using integral_mono_ae hi (integrable_const (δ^2)) hx

#print axioms Joining.prob
#print axioms plan_floor
#print axioms plan_cost
#print axioms tl_le

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E}
variable {C : Set E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem square_modulus (hC : IsCompact C) (g : BoundedContinuousFunction E ℝ)
    {α : ℝ} (ha : 0 < α) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖^2 ≤ α + K * dist x y ^ 2 := by
  obtain ⟨δ,hd,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous g.continuous.continuousOn)
    (Real.sqrt α) (Real.sqrt_pos.2 ha)
  refine ⟨(2*‖g‖/δ)^2,sq_nonneg _,fun x hx y hy => ?_⟩
  by_cases h : dist x y < δ
  · have hi := hw x hx y hy h
    rw [dist_eq_norm] at hi
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hi.le 2).trans_eq (Real.sq_sqrt ha.le)
  · apply le_add_of_nonneg_of_le ha.le
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    calc
      _ ≤ 2*‖g‖ := by linarith only [g.norm_coe_le_norm x,g.norm_coe_le_norm y]
      _ = (2*‖g‖/δ)*δ := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (not_lt.mp h) (by positivity)

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pull_error {X : Type*} [MeasurableSpace X] {ξ : Measure X} [IsFiniteMeasure ν]
    {f : X → E} (hm : MeasurePreserving f ξ ν)
    (hu : MemLp u (↑(2:ℕ)) ν) (hv : MemLp v (↑(2:ℕ)) ν) :
    error ξ 2 (u ∘ f) (v ∘ f) = error ν 2 u v := by
  have hi := (hu.sub hv).integrable_norm_pow'.aestronglyMeasurable
  rw [← hm.map_eq] at hi
  unfold error
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable hi).symm

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pull_in {X : Type*} [MeasurableSpace X] {ξ : Measure X}
    {f : X → E} (hm : MeasurePreserving f ξ ν) (hc : MeasurableSet C)
    (hs : ∀ᵐ x ∂ν, x ∈ C) : ∀ᵐ x ∂ξ, f x ∈ C := by
  rw [← hm.map_eq] at hs
  exact (ae_map_iff hm.measurable.aemeasurable hc).mp hs

theorem Joining.positions (p : Joining μ ν) [IsProbabilityMeasure μ]
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C) :
    Integrable (fun z => dist z.1 z.2 ^ 2) p.law := by
  have := p.prob
  obtain ⟨B,_,hb⟩ := (Metric.isBounded_iff_exists_ge 1).mp hc.isBounded
  refine Integrable.of_bound (measurable_fst.dist measurable_snd |>.pow_const 2
    |>.aestronglyMeasurable) (B^2) ?_
  filter_upwards [pull_in p.first hc.measurableSet hμ,pull_in p.second hc.measurableSet hν]
    with z h1 h2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hb h1 h2) 2

theorem Joining.test (p : Joining μ ν) [IsProbabilityMeasure μ]
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    {g : E → ℝ} (hu : MemLp g (↑(2:ℕ)) μ) (hv : MemLp g (↑(2:ℕ)) ν)
    {α K : ℝ} (hm : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖^2 ≤ α + K * dist x y ^ 2) :
    error p.law 2 (g ∘ Prod.fst) (g ∘ Prod.snd) ≤ α + K * p.space := by
  have := p.prob
  have hi := (p.positions hc hμ hν).const_mul K
  have hj := ((hu.comp_measurePreserving p.first).sub
    (hv.comp_measurePreserving p.second)).integrable_norm_pow'
  have hb : error p.law 2 (g ∘ Prod.fst) (g ∘ Prod.snd) ≤
      ∫ z, α + K * dist z.1 z.2 ^ 2 ∂p.law := by
    refine integral_mono_ae hj ((integrable_const _).add hi) ?_
    filter_upwards [pull_in p.first hc.measurableSet hμ,pull_in p.second hc.measurableSet hν]
      with z h1 h2
    exact hm _ h1 _ h2
  simpa [integral_add (integrable_const _) hi,integral_const_mul,Joining.space] using hb

#print axioms square_modulus
#print axioms pull_error
#print axioms pull_in
#print axioms Joining.positions
#print axioms Joining.test

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E}
variable {C : Set E}

/-- Restore the single integral, including integrability of both parts of (2.7). -/
theorem tl_formula [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    (hu : MemLp u (↑(2:ℕ)) μ) (hv : MemLp v (↑(2:ℕ)) ν) :
    tl μ ν u v = ⨅ p : Joining μ ν,
      Real.sqrt (∫ z, (dist z.1 z.2 ^ 2 + |u z.1 - v z.2| ^ 2) ∂p.law) := by
  refine iInf_congr fun p => congrArg Real.sqrt ?_
  have := p.prob
  have hj := ((hu.comp_measurePreserving p.first).sub
    (hv.comp_measurePreserving p.second)).integrable_norm_pow'
  simpa only [Joining.cost,Joining.space,error,Pi.sub_apply,Function.comp_apply,Real.norm_eq_abs]
    using (integral_add (p.positions hc hμ hν) hj).symm

#print axioms tl_formula

end NonLocalLib.Application.G6.Physical
