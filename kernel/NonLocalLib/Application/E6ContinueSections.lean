module

public import NonLocalLib.Application.E6ContinueUpgrade
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Bochner measurability of an L¹-valued time derivative

A product-measurable representative gives strongly measurable time
sections in L¹. We show that distances to fixed L¹ functions are
measurable and use a countable ball cover of every open set.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Sections
open TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b L : ℝ}
    {q : X × ℝ → ℝ} {U : ℝ → Lp ℝ 1 μ}

open scoped Classical in
def value (μ : Measure X) (q : X × ℝ → ℝ) (t : ℝ) : Lp ℝ 1 μ :=
  if h : Integrable (fun x => q (x,t)) μ then h.toL1 _ else 0

theorem coe_value {t : ℝ} (ht : Integrable (fun x => q (x,t)) μ) :
    ⇑(value μ q t) =ᵐ[μ] fun x => q (x,t) := by
  rw [value,dite_eq_left ht]
  exact ht.coeFn_toL1

theorem dist_meas [SFinite μ] (hq : Measurable q) (v : Lp ℝ 1 μ) :
    Measurable fun t => dist (value μ q t) v := by
  classical
  have hs : MeasurableSet {t | Integrable (fun x => q (x,t)) μ} :=
    measurableSet_integrable (f := fun t x => q (x,t))
      (hq.comp measurable_swap).stronglyMeasurable
  have hi : Measurable fun t => ∫ x, |q (x,t)-v x| ∂μ :=
    (hq.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_fst)).norm.stronglyMeasurable
      |>.integral_prod_left' |>.measurable
  suffices h : (fun t => dist (value μ q t) v) =
      fun t => if Integrable (fun x => q (x,t)) μ then ∫ x, |q (x,t)-v x| ∂μ else dist 0 v by
    rw [h]
    exact Measurable.ite hs hi measurable_const
  funext t
  by_cases ht : Integrable (fun x => q (x,t)) μ
  · rw [ite_eq_left ht,← Entropy.diff_eq]
    exact integral_congr_ae ((coe_value ht).mono fun _ hx => by dsimp only; rw [hx])
  · rw [ite_eq_right ht,value,dite_eq_right ht]

theorem strongly [SFinite μ] [IsSeparable μ] (hq : Measurable q) :
    StronglyMeasurable (value μ q) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let := borel (Lp ℝ 1 μ)
  have : BorelSpace (Lp ℝ 1 μ) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r hr hs' using fun v : s => Metric.isOpen_iff.mp hs v v.property
  obtain ⟨d,hd,hcov⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    (fun v : s => Metric.ball (v : Lp ℝ 1 μ) (r v)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
  have he : s = ⋃ v ∈ d, Metric.ball (v : Lp ℝ 1 μ) (r v) :=
    Subset.antisymm hcov (iUnion₂_subset fun v _ => hs' v)
  rw [he]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hd fun v _ =>
    measurableSet_lt (dist_meas hq v.val) measurable_const

theorem essential [SFinite μ] [IsSeparable μ] (hq : Measurable q)
    (hb : ∀ᵐ t ∂volume.restrict (Ioi a), Integrable (fun x => q (x,t)) μ ∧
      (∫ x, |q (x,t)| ∂μ) ≤ L) :
    MemLp (value μ q) ⊤ (volume.restrict (Ioi a)) := by
  apply memLp_top_of_bound (strongly hq).aestronglyMeasurable L
  filter_upwards [hb] with t ht
  rw [L1.norm_eq_integral_norm]
  refine le_trans (Eq.le (integral_congr_ae ?_)) ht.2
  filter_upwards [coe_value ht.1] with x hx
  rw [hx,Real.norm_eq_abs]

end Sections

end NonLocalLib.Application.E6Continue
