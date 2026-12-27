module

public import NonLocalLib.Application.E6LocalOrderOsc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control every nearby ball average by the same oscillation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {R : ℕ → ℝ}
theorem around (x : E) (u : E → ℝ) (r : ℝ) :
    (∫ z in closedBall (0:E) r, |u (x-z)-u x|) =
    ∫ y in closedBall x r, |u y-u x| := by
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_sub_left_eq_self (μ:=volume)
      ((closedBall x r).indicator (fun y => |u y-u x|)) x]
  apply integral_congr_ae
  filter_upwards with z
  simp only [indicator,mem_closedBall,sub_zero,dist_eq_norm,sub_sub_cancel_left,norm_neg]

theorem deviation (hu : Integrable u) (hr : 0 < r) {x : E} (hx : x ∈ ball z r) :
    dist (u x) (avg u z r) ≤ oscill u r x := by
  have hs : closedBall z r ⊆ closedBall x (2*r) := by
    intro y hy
    have b : dist z x ≤ r := by rw [dist_comm]; exact (mem_ball.mp hx).le
    exact mem_closedBall.mpr ((dist_triangle _ z _).trans
      ((add_le_add (mem_closedBall.mp hy) b).trans_eq (two_mul r).symm))
  have hi : IntegrableOn (fun y => u y - u x) (closedBall x (2*r)) :=
    hu.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)
  have hm := setIntegral_mono_set hi.abs (ae_of_all _ fun _ => abs_nonneg _) (show closedBall z r ≤ᵐ[volume] closedBall x (2*r) from Eventually.of_forall (fun _ h => hs h))
  have ht := (abs_integral_le_integral_abs (μ:=volume.restrict (closedBall z r))
    (f:=fun y => u y-u x)).trans hm
  rw [integral_sub hu.integrableOn (integrableOn_const measure_closedBall_lt_top.ne),
    setIntegral_const,smul_eq_mul] at ht
  have hp := vol_pos z hr
  have he : volume.real (closedBall (0:E) r) = volume.real (closedBall z r) := by
    rw [Measure.addHaar_real_closedBall _ _ hr.le,Measure.addHaar_real_closedBall _ _ hr.le]
  rw [dist_comm,Real.dist_eq,avg,oscill,around,he,div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right ht hp.le

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
