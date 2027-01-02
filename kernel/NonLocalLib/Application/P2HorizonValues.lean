module

public import NonLocalLib.Application.P2StateDerivative
public import NonLocalLib.Kernel.TaggedIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — classical values on the horizon and the origin

Each continuous state on the closed ball has bounded values and
convergent tagged sums on the open ball. The unit vector may jump
at the zero bond. Its scalar intensity vanishes there, which restores
continuity of the vector force.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} {Y Z : Vec3 → Vec3}

def Regular (δ : ℝ) (Y : Vec3 → Vec3) :=
  (∃ B : ℝ, ∀ x ∈ ball (0:Vec3) δ, ‖Y x‖ ≤ B) ∧ Integrable Y (bonds δ) ∧
  TaggedIntegral.HasValue (ball 0 δ) volume Y (∫ x, Y x ∂bonds δ) ∧
  MemLp Y 2 (bonds δ)

theorem regular (δ : ℝ) (hy : ContinuousOn Y (closedBall 0 δ)) : Regular δ Y := by
  have hk := isCompact_closedBall (0:Vec3) δ
  obtain ⟨hb,hi,ht⟩ := TaggedIntegral.continuous_value (μ:=volume) hk
    measurableSet_ball ball_subset_closedBall hy
  refine ⟨hb,hi,ht,(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr ?_⟩
  exact ((hy.norm.pow 2).integrableOn_compact hk).mono_set ball_subset_closedBall

def Noncollapsed (Y : Vec3 → Vec3) := ∀ x, Y x = 0 ↔ x = 0

theorem free_of_ae {U : State δ} (he : U =ᵐ[bonds δ] Y) (hn : Noncollapsed Y) :
    Ordinary.free U := by
  have h₀ : ∀ᵐ x ∂bonds δ, x ≠ (0:Vec3) := ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [he,h₀] with x hx hz
  exact hx.symm ▸ mt (hn x).mp hz

theorem continuous_state {y : Vec3 → Vec3} (hy : Continuous y) (x : Vec3) :
    Continuous (configuration y x) :=
  (hy.comp (continuous_const.add continuous_id)).sub continuous_const

theorem continuous_force (δ k α : ℝ) (hw : Continuous w)
    (hy : Continuous Y) (hn : Noncollapsed Y) :
    Continuous (force δ k α w Y) := by
  have ht : Continuous (intensity δ k α w Y) := by
    unfold intensity deviation
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  by_cases he : Y x = 0
  · have hx := (hn x).mp he
    subst x
    have hi : intensity δ k α w Y 0 = 0 := by simp [intensity,deviation,he]
    have hf : force δ k α w Y 0 = 0 := by simp [force,he]
    rw [ContinuousAt,hf,tendsto_zero_iff_norm_tendsto_zero]
    have hz := (ht.norm.continuousAt (x:=(0:Vec3))).tendsto
    rw [hi,norm_zero] at hz
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hz
    rw [force,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (WeightedDirection.unit_bound (Y y))
  exact ht.continuousAt.smul ((WeightedDirection.unit_continuous he).comp hy.continuousAt)

theorem congr_dilation (h : Y =ᵐ[bonds δ] Z) : dilation δ w Y = dilation δ w Z := by
  unfold dilation
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [contribution,contribution,hx]

theorem congr_force (h : Y =ᵐ[bonds δ] Z) (k α : ℝ) :
    force δ k α w Y =ᵐ[bonds δ] force δ k α w Z := by
  filter_upwards [h] with x hx
  simp only [force,intensity,deviation,hx,congr_dilation h]

theorem congr_energy (h : Y =ᵐ[bonds δ] Z) (k α : ℝ) :
    energy δ k α w Y = energy δ k α w Z := by
  unfold P2Isotropy.energy
  rw [congr_dilation h]
  congr 2
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [deviation,deviation,hx,congr_dilation h]

#print axioms regular
#print axioms continuous_force
#print axioms congr_energy

end NonLocalLib.Application.P2.Constitutive
