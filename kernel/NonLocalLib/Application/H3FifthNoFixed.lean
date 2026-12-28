module

public import NonLocalLib.Application.H3
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Stationary increments and continuity at any deterministic positive time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock Function
namespace Change
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {U : W → ℝ → ℝ}


def mesh (n : ℕ) := 1/((n:ℝ)+1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem mesh_left (t : ℝ) : Tendsto (fun n => t-mesh n) atTop (𝓝[<] t) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using mesh_limit.const_sub t,Eventually.of_forall fun n => sub_lt_self _ (mesh_pos n)⟩

theorem mesh_right : Tendsto mesh atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨mesh_limit,Eventually.of_forall mesh_pos⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem mesh_jump (ha : ∀ ω, IsCadlag (A ω)) (t : ℝ) (ω : Ω) :
    Tendsto (fun n => A ω t - A ω (t-mesh n)) atTop
      (𝓝 (A ω t - leftLim (A ω) t)) := by
  obtain ⟨l,hl⟩ := (ha ω).tendsto_nhdsLT t
  rw [leftLim_eq_of_tendsto hl]
  exact (hl.comp (mesh_left t)).const_sub _

def Stationary (P : Measure Ω) (A : Ω → ℝ → E) :=
  ∀ t r : ℝ, 0 < r → r ≤ t →
    P.map (fun ω => A ω t - A ω (t-r)) = P.map (fun ω => A ω r)

theorem no_fixed (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t))
    (h₀ : ∀ᵐ ω ∂P, A ω 0 = 0) (hs : Stationary P A) (ht : 0 < t) :
    ∀ᵐ ω ∂P, leftLim (A ω) t = A ω t := by
  have hsmall : TendstoInMeasure P (fun n ω => A ω (mesh n)) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm _).aestronglyMeasurable)
    filter_upwards [h₀] with ω hω
    rw [← hω]
    exact ((ha ω).isRightContinuous 0).tendsto.comp mesh_right
  have he : TendstoInMeasure P (fun n ω => A ω t - A ω (t-mesh n)) atTop (fun _ => 0) := by
    apply tendstoInMeasure_iff_norm.mpr
    intro ε hε
    apply (tendstoInMeasure_iff_norm.mp hsmall ε hε).congr'
    filter_upwards [mesh_limit.eventually (gt_mem_nhds ht)] with n hn
    let E₀ := {v : E | ε ≤ ‖v - 0‖}
    have hset : MeasurableSet E₀ := measurableSet_le measurable_const
      (measurable_id.sub measurable_const).norm
    have hh := congrArg (fun μ : Measure E => μ E₀) (hs t _ (mesh_pos n) hn.le)
    have hh' : Measurable (fun ω => A ω t - A ω (t-mesh n)) := (hm _).sub (hm _)
    rw [Measure.map_apply hh' hset,Measure.map_apply (hm _) hset] at hh
    exact hh.symm
  have hlim : TendstoInMeasure P (fun n ω => A ω t - A ω (t-mesh n)) atTop
      (fun ω => A ω t - leftLim (A ω) t) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hm _).sub (hm _)).aestronglyMeasurable)
      (Eventually.of_forall (mesh_jump ha t))
  filter_upwards [tendstoInMeasure_ae_unique hlim he] with ω hω
  exact (sub_eq_zero.mp hω).symm

#print axioms no_fixed

end Change

end NonLocalLib.Application.H3Fifth
