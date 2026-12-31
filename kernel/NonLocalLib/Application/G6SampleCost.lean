module

public import NonLocalLib.Application.G6ClusterLimits
public import NonLocalLib.Kernel.GraphLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Euclidean data and the empirical clustering functional
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {J : Type*} [Fintype J] [Nonempty J] {m : Bool}
    {d : ℝ} {z : I → Coordinates I} {X : J → Coordinates I} {l : J → I}

def objective (X : J → Coordinates I) (z : I → Coordinates I) :=
  ∑ j, nearest z (X j) ^ 2

def Minimizes (X : J → Coordinates I) (z : I → Coordinates I) (l : J → I) :=
  (∀ b, objective X z ≤ objective X b) ∧
    ∀ j, nearest z (X j) = dist (X j) (z (l j))

omit [Nonempty I] in
theorem direction_rescale (m : Bool) (hd : 0 < d) (x : Coordinates I) :
    direction m (d • x) = (if m then (1:ℝ) else d) • direction m x := by
  cases m
  · rfl
  simp only [direction,ite_eq_left,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hd,
    mul_inv_rev,smul_smul,inv_mul_cancel_right₀ hd.ne']

theorem nearest_rescale (hd : 0 < d) (z : I → Coordinates I) (x : Coordinates I) :
    nearest (d • z) (d • x) = d * nearest z x := by
  obtain ⟨i,hi⟩ := hit z x
  obtain ⟨j,hj⟩ := hit (d • z) (d • x)
  have he (l : I) : dist (d • x) ((d • z) l) = d * dist x (z l) := by
    rw [Pi.smul_apply,dist_smul₀,Real.norm_eq_abs,abs_of_pos hd]
  apply le_antisymm
  · rw [hi,← he]
    exact infDist_le_dist_of_mem (mem_range_self _)
  rw [hj,he]
  exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (mem_range_self _)) hd.le

omit [Nonempty J] in
theorem objective_rescale (hd : 0 < d) (X : J → Coordinates I) (z : I → Coordinates I) :
    objective (d • X) (d • z) = d^2 * objective X z := by
  simp only [objective,Pi.smul_apply,nearest_rescale hd,mul_pow,Finset.mul_sum]

omit [Nonempty J] in
theorem Minimizes.rescale (h : Minimizes X z l) (hd : 0 < d) :
    Minimizes (d • X) (d • z) l := by
  constructor
  · intro b
    have he := mul_le_mul_of_nonneg_left (h.1 (d⁻¹ • b)) (sq_nonneg d)
    rw [← objective_rescale hd,← objective_rescale hd,smul_inv_smul₀ hd.ne'] at he
    exact he
  intro j
  rw [Pi.smul_apply,nearest_rescale hd,h.2 j,Pi.smul_apply,dist_smul₀,Real.norm_eq_abs,
    abs_of_pos hd]

#print axioms direction_rescale
#print axioms nearest_rescale
#print axioms objective_rescale
#print axioms Minimizes.rescale

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {J : Type*} [Fintype J] [Nonempty J] {m : Bool}
    {d : ℝ} {z : I → Coordinates I} {X : J → Coordinates I} {l : J → I}

open NonLocalLib.Kernel.RadialGraph
variable [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Nonempty J] [Nonempty I] in
theorem sum_cost (X : J → Coordinates I) (z : I → Coordinates I) :
    cost ((equalMass J).map X) z = (Fintype.card J : ℝ)⁻¹ * objective X z := by
  have hx : Measurable X := measurable_of_countable _
  have hc : Continuous (fun x => nearest z x ^ 2) :=
    (continuous_infDist_pt (range z)).pow 2
  rw [cost,integral_map hx.aemeasurable hc.aestronglyMeasurable,equalMass,
    integral_smul_measure,integral_count,ENNReal.toReal_inv, ENNReal.toReal_natCast,smul_eq_mul]
  rfl

omit [Nonempty I] in
theorem sum_best (X : J → Coordinates I) (z : I → Coordinates I) :
    Best ((equalMass J).map X) z ↔ ∀ b, objective X z ≤ objective X b := by
  have h : 0 < (Fintype.card J : ℝ)⁻¹ := by positivity
  simp only [Best,sum_cost,mul_le_mul_iff_right₀ h]

theorem sum_minimizer (X : J → Coordinates I) :
    ∃ z l, Minimizes X z l := by
  let _ : IsProbabilityMeasure (equalMass J) := by
    constructor
    have hh : (↑(Fintype.card J) : ℝ≥0∞) ≠ 0 := by positivity
    simp [equalMass,ENNReal.inv_mul_cancel hh (by finiteness)]
  have hx : MemLp X 2 (equalMass J) := by
    apply MemLp.of_bound (measurable_of_countable X).aestronglyMeasurable (∑ j, ‖X j‖)
    exact Eventually.of_forall fun j =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  let _ := prob hx.aemeasurable
  obtain ⟨z,hz⟩ := G6Compact.attained (I:=I) (moment hx)
  choose l hl using fun j => hit z (X j)
  exact ⟨z,l,(sum_best X z).mp hz,hl⟩

#print axioms sum_cost
#print axioms sum_best
#print axioms sum_minimizer

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable {J : Type*} [Fintype J] [Nonempty J] {m : Bool}
    {d : ℝ} {z : I → Coordinates I} {X : J → Coordinates I} {l : J → I}

open NonLocalLib.Kernel.RadialGraph
variable [MeasurableSpace J] [MeasurableSingletonClass J]

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : J → Ω}

/-- Restrictions on the original samples, without normalizing each
part to total mass one. -/
def sampleParts (μ : Measure Ω) [IsFiniteMeasure μ] (x : J → Ω) (l : J → I) (i : I) :
    FiniteMeasure Ω :=
  ⟨μ.restrict (x '' {j | l j = i}),inferInstance⟩

omit [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype I] in
theorem extension (hx : Function.Injective x) (l : J → I) :
    ∃ L : Ω → I, (∀ j, L (x j) = l j) ∧ ∀ i, MeasurableSet {y | L y = i} := by
  let a : I := Classical.arbitrary _
  let L (y : Ω) := if h : y ∈ range x then l h.choose else a
  have hL (j) : L (x j) = l j := by
    have hj : x j ∈ range x := mem_range_self j
    unfold L
    rw [dite_eq_left hj,hx hj.choose_spec]
  refine ⟨L,hL,fun i => ?_⟩
  by_cases hi : a = i
  · have hb : {y | L y = i}ᶜ ⊆ range x := by
      intro y hy
      by_contra he
      exact hy (by change L y = i; unfold L; rw [dite_eq_right he, hi])
    simpa only [compl_compl] using ((finite_range x).subset hb).measurableSet.compl
  have hb : {y | L y = i} ⊆ range x := by
    intro y hy
    by_contra he
    have hh : L y = i := hy
    unfold L at hh
    rw [dite_eq_right he] at hh
    exact hi hh
  exact ((finite_range x).subset hb).measurableSet

theorem Minimizes.transport (h : Minimizes X z l) (hx : Function.Injective x)
    (hm : MeasurePreserving x (equalMass J) μ)
    {Y : Ω → Coordinates I} (hy : AEMeasurable Y μ) (he : ∀ j, Y (x j) = X j) :
    ∃ L, Clustered μ Y z L ∧ parts μ L = sampleParts μ x l := by
  have hr : ∀ᵐ y ∂μ, y ∈ range x := by
    rw [← hm.map_eq]
    exact (ae_map_iff hm.measurable.aemeasurable (finite_range x).measurableSet).mpr
      (Eventually.of_forall fun j => mem_range_self j)
  obtain ⟨L,hL,hb⟩ := extension hx l
  refine ⟨L,⟨?_,hb,?_⟩,?_⟩
  · have ha : AEMeasurable Y ((equalMass J).map x) := by rwa [hm.map_eq]
    rw [← hm.map_eq,ha.map_map_of_aemeasurable hm.measurable.aemeasurable,
      show Y ∘ x = X from funext he]
    exact (sum_best X z).mpr h.1
  · filter_upwards [hr] with y hy
    obtain ⟨j,rfl⟩ := hy
    rw [he,hL]
    exact h.2 j
  funext i
  apply Subtype.ext
  apply Measure.restrict_congr_set
  filter_upwards [hr] with y hy
  obtain ⟨j,rfl⟩ := hy
  rw [hL]
  refine ⟨fun h => ⟨j,h,rfl⟩,?_⟩
  rintro ⟨k,hk,he'⟩
  exact (hx he') ▸ (show l k = i from hk)

#print axioms extension
#print axioms Minimizes.transport

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsProbabilityMeasure ν]

variable [LinearOrder I] {z : I → H}

omit [InnerProductSpace ℝ H] [BorelSpace H] in
theorem Best.occupied (best : Best ν z) (hx : MemLp id 2 ν) (embed : I ↪ ν.support)
    (i : I) : 0 < ν (Cell z i) := by
  by_contra! h
  have hn : ∀ᵐ x ∂ν, x ∉ Cell z i := by
    rw [ae_iff]
    simpa using le_bot_iff.mp h
  obtain ⟨x,hx'⟩ := hn.exists
  obtain ⟨j,hj,_⟩ := partition z x
  have hij : j ≠ i := fun he => hx' (he ▸ hj)
  let w := Function.update z i (z j)
  have hw (u : I → H) : Integrable (fun x => nearest u x ^ 2) ν :=
    (square_integrable hx u).integrable_sq
  have hc : cost ν w ≤ cost ν z := by
    apply integral_mono_ae (hw w) (hw z)
    filter_upwards [hn] with y hy
    obtain ⟨k,hk,_⟩ := partition z y
    have hki : k ≠ i := fun he => hy (he ▸ hk)
    rw [hk.1,← show w k = z k from Function.update_of_ne hki _ _]
    exact test_center _ _ _
  have hb : Best ν w := fun b => hc.trans (best b)
  exact hij (hb.distinct hx embed ((Function.update_of_ne hij (z j) z).trans
    (Function.update_self i (z j) z).symm))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : I → Lp ℝ 2 μ} {m : Bool} {w : I → Coordinates I}

theorem occupied (hu : Orthonormal ℝ U)
    (hw : Best (μ.map (feature m (canonical U))) w) (i : I) :
    0 < (limitParts μ (feature m (canonical U)) w i : Measure Ω) univ := by
  have hy : MemLp (feature m (canonical U)) 2 μ :=
    square m (fun i => Lp.memLp (U i))
  let _ := prob hy.aemeasurable
  have hc := hw.occupied (moment hy) (Classical.choice (adequate m hu)) i
  change 0 < (μ.restrict (feature m (canonical U) ⁻¹' Cell w i)) univ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rwa [Measure.map_apply_of_aemeasurable hy.aemeasurable (measurable_cell w i)] at hc

#print axioms Best.occupied
#print axioms occupied

end NonLocalLib.Application.G6.Clustering
