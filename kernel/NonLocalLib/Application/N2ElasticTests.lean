module

public import NonLocalLib.Application.N2ElasticMoving
public import NonLocalLib.Kernel.WeakClosure
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

/-- Vector-valued H¹ represented by the component graphs. -/
abbrev LocalField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  Fin (finrank ℝ E) → Jet E

def localSpace (Ω : Set E) (V : LocalField E) : Prop := ∀ i, V i ∈ dirichlet Ω

def values (V : LocalField E) : VectorField E := fun i => (V i).1

def tensor (V : LocalField E) : Tensor E := fun i => (V i).2

def magnitude (A : Tensor E) : ℝ := ∑ i, ∑ j, ‖A i j‖

variable {V : LocalField E} {Z : ℕ → LocalField E} {radii : ℕ → ℝ}

omit [Nontrivial E] in
section

theorem values_cont : Continuous (values (E := E)) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)

theorem tensor_cont : Continuous (tensor (E := E)) :=
  continuous_pi fun i => continuous_snd.comp (continuous_apply i)

theorem magnitude_cont : Continuous (magnitude (E := E)) := by
  unfold magnitude
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_apply i)).norm

theorem angular_meas (A : Tensor E) : StronglyMeasurable (angular A) := by
  unfold angular
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  apply Finset.stronglyMeasurable_fun_sum
  intro j _
  exact (probe_measurable i j).stronglyMeasurable.smul stronglyMeasurable_const

theorem angular_bound (A : Tensor E) (z : E) : ‖angular A z‖ ≤ magnitude A :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => probeRow_bound i (A i) z)

theorem strain_bound (h : localSpace Ω V) (hr : r ∈ Ioc (0:ℝ) 1) (z : E) :
    ‖strain (values V) r z‖ ≤ magnitude (tensor V) := by
  rw [strain_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => axisSlope_bound i (h i) hr z)

theorem strain_limit (h : localSpace Ω V) (w : ∀ j, localSpace Ω (Z j))
    (lim : Tendsto Z atTop (𝓝 V)) (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1)
    (shrinks : Tendsto radii atTop (𝓝 0)) (z : E) :
    Tendsto (fun j => strain (values (Z j)) (radii j) z) atTop (𝓝 (angular (tensor V) z)) := by
  simp_rw [strain_sum]
  exact tendsto_finsetSum _ fun i _ => axisSlope_limit i (h i)
    (fun j => w j i) (tendsto_pi_nhds.mp lim i) hr shrinks z

theorem angular_mem (p : Profile E k) (A : Tensor E) :
    MemLp (angular A) 2 (momentLaw E k) := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  exact MemLp.of_bound (angular_meas A).aestronglyMeasurable _ (Eventually.of_forall (angular_bound A))

theorem strain_mem (p : Profile E k) (h : localSpace Ω V) (hr : r ∈ Ioc (0:ℝ) 1) :
    MemLp (strain (values V) r) 2 (momentLaw E k) := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  exact MemLp.of_bound (strain_meas _ _).aestronglyMeasurable _
    (Eventually.of_forall (strain_bound h hr))

theorem strain_L2 (p : Profile E k) (h : localSpace Ω V) (w : ∀ j, localSpace Ω (Z j))
    (lim : Tendsto Z atTop (𝓝 V)) (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1)
    (shrinks : Tendsto radii atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, ‖strain (values (Z j)) (radii j) z - angular (tensor V) z‖ ^ 2
      ∂momentLaw E k) atTop (𝓝 0) := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  have D := (magnitude_cont.tendsto (tensor V)).comp ((tensor_cont.tendsto V).comp lim)
  obtain ⟨C,b⟩ := uniform_of_eventual (D.eventually
    (ge_mem_nhds (lt_add_one (magnitude (tensor V)))))
  let F := fun j z => ‖strain (values (Z j)) (radii j) z - angular (tensor V) z‖ ^ 2
  have hi (j) : AEStronglyMeasurable (F j) (momentLaw E k) :=
    ((strain_meas _ _).sub (angular_meas _)).norm.measurable.pow_const _ |>.aestronglyMeasurable
  have bd (j) : ∀ᵐ z ∂momentLaw E k, ‖F j z‖ ≤ (C + magnitude (tensor V)) ^ 2 := by
    filter_upwards with z
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add ((strain_bound (w j) (hr j) z).trans (b j)) (angular_bound _ z))) _
  have t : ∀ᵐ z ∂momentLaw E k, Tendsto (fun j => F j z) atTop (𝓝 0) := by
    filter_upwards with z
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (((strain_limit h w lim hr shrinks z).sub_const (angular (tensor V) z)).norm.pow 2)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence _ hi (integrable_const _) bd t

end

end Elastic

end NonLocalLib.Application.N2
