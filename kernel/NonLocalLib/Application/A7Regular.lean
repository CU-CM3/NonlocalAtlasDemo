module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7FirstLevel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Continuous representatives and uniform bounds at every point
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
open Real Module

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open Jump.Square ProfileFlow
variable {U : Set X} {d : X → ℝ} {b : ℝ}

variable {R : ℝ}

theorem gain_continuous (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (u : SquareData U) : ContinuousOn (gain J U u) (closure U) := by
  let _ := finite_volume hb
  let f : X × X → ℝ := fun z => J (z.1-z.2)
  have hf : Continuous f := hJ.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M,hM⟩ := (hb.isCompact_closure.prod hb.isCompact_closure).exists_bound_of_continuousOn
    hf.continuousOn
  apply continuousOn_of_dominated (bound:=fun y => M*‖u y‖)
  · intro x _
    exact ((hJ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _))
  · intro x hx
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (x,y) ⟨hx,subset_closure hy⟩) (norm_nonneg _)
  · exact (memLp_one_iff_integrable.mp (in_one u)).norm.const_mul _
  filter_upwards with y
  exact ((hJ.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn

theorem everywhere_le (hU : IsOpen U) {f : X → ℝ} (hc : ContinuousOn f U)
    (h : ∀ᵐ x ∂volume.restrict U, f x ≤ R) : ∀ x ∈ U, f x ≤ R := by
  have hi : U ⊆ closure (interior U) := by rw [hU.interior_eq]; exact subset_closure
  have he : (fun x => max (f x) R) =ᵐ[volume.restrict U] fun _ => R :=
    h.mono fun _ hx => max_eq_right hx
  intro x hx
  exact max_eq_right_iff.mp (Measure.eqOn_of_ae_eq he
    ((show Continuous (fun s : ℝ => max s R) by fun_prop).comp_continuousOn hc) continuousOn_const hi hx)

def Represents (U : Set X) (v : SquareData U) (f : X → ℝ) :=
  ContinuousOn f U ∧ ⇑v =ᵐ[volume.restrict U] f

def Regular (U : Set X) (v : SquareData U) := ∃ f, Represents U v f

theorem Regular.scale {v : SquareData U} (hv : Regular U v) (a : ℝ) : Regular U (a • v) := by
  obtain ⟨f,hf,he⟩ := hv
  refine ⟨fun x => a*f x,continuousOn_const.mul hf,?_⟩
  filter_upwards [he,Lp.coeFn_smul a v] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,hx]

theorem Regular.add {v w : SquareData U} (hv : Regular U v) (hw : Regular U w) :
    Regular U (v+w) := by
  obtain ⟨f,hf,he⟩ := hv
  obtain ⟨g,hg,hh⟩ := hw
  refine ⟨fun x => f x + g x,hf.add hg,?_⟩
  filter_upwards [he,hh,Lp.coeFn_add v w] with x hx hy hz
  rw [hz,Pi.add_apply,hx,hy]

end NonLocalLib.Application.A7.Fifth
