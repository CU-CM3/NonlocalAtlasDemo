module

public import NonLocalLib.Application.P19HorizonCoercive
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual radial bond measure, including vanishing or degenerate weights
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


def disk (n : ℕ) := volume.restrict (ball (0 : Space n) 1)

def bonds (n : ℕ) (J : ℝ → ℝ) := (disk n).withDensity (fun ξ => ENNReal.ofReal (J ‖ξ‖))

structure Influence (n : ℕ) (J : ℝ → ℝ) : Prop where
  meas : AEMeasurable (fun ξ : Space n => J ‖ξ‖) (disk n)
  bounds : ∃ M : ℝ, ∀ᵐ ξ : Space n ∂disk n, 0 ≤ J ‖ξ‖ ∧ J ‖ξ‖ ≤ M

theorem finite_bonds (h : Influence n J) : IsFiniteMeasure (bonds n J) := by
  have : IsFiniteMeasure (disk n) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨M,hM⟩ := h.bounds
  have hi : Integrable (fun ξ : X => J ‖ξ‖) (disk n) := by
    apply (integrable_const M).mono' h.meas.aestronglyMeasurable
    filter_upwards [hM] with ξ hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  exact isFiniteMeasure_withDensity_ofReal hi.2

theorem bonds_ac (n : ℕ) (J : ℝ → ℝ) : bonds n J ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem bonds_size (n : ℕ) (J : ℝ → ℝ) : UnitMass (bonds n J) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:Space n)) (ε:=1))]
    with ξ hξ
  exact (mem_ball_zero_iff.mp hξ).le

theorem bonds_even (n : ℕ) (J : ℝ → ℝ) :
    MeasurePreserving Neg.neg (bonds n J) (bonds n J) := by
  have hb : Neg.neg ⁻¹' (ball (0:Space n) 1) = ball (0:Space n) 1 := by
    ext x
    simp
  have hp : MeasurePreserving Neg.neg (disk n) (disk n) := by
    simpa only [hb,disk] using (Measure.measurePreserving_neg (volume : Measure (Space n))).restrict_preimage
      (show MeasurableSet (ball (0:Space n) 1) from measurableSet_ball)
  refine ⟨measurable_neg,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs,bonds,withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  simpa only [norm_neg] using (hp.restrict_preimage hs).lintegral_comp_emb
    (MeasurableEquiv.neg (Space n)).measurableEmbedding (fun ξ => ENNReal.ofReal (J ‖ξ‖))

theorem bonds_formula (h : Influence n J) (g : X → ℝ) :
    (∫ ξ, g ξ ∂bonds n J) = ∫ ξ in ball (0:Space n) 1, J ‖ξ‖ * g ξ := by
  rw [bonds,integral_withDensity_eq_integral_toReal_smul₀ h.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨M,hM⟩ := h.bounds
  apply integral_congr_ae
  filter_upwards [hM] with ξ hx
  rw [ENNReal.toReal_ofReal hx.1,smul_eq_mul]

end NonLocalLib.Application.P19.Horizon
