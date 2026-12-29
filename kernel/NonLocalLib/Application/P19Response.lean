module
public import NonLocalLib.Application.P19Auxiliary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The exact cancellation of the vertical derivative in the mixed work
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}


variable {H R : ℝ}

theorem axial_action (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (hr : 0 < R) (ht : closedBall c R ⊆ Ioo a b) (hg : ContDiff ℝ 1 g)
    (hp : TestOn U (cylinder e g (probe c R))) (p : Body d) :
    work U w (cylinder e g (probe c R)) p e =
      ∫ z, response e (cutValue U w p) c R z * g z := by
  obtain ⟨hi',ha⟩ := cut_work ho hi hp p e
  rw [ha,split_integral he hi']
  apply integral_congr_ae
  filter_upwards with z
  rw [response,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  have heq := cylinder_derivative he (probeTest hr ht) hg z t
  simp only [probeTest] at heq
  rw [heq]
  change _ * (g z * deriv (probe c R) t) =
    cutValue U w p (point e z t) * deriv (probe c R) t * g z
  ring

theorem subtract_response (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (hr : 0 < R) (ht : closedBall c R ⊆ Ioo a b) (hg : ContDiff ℝ 1 g)
    (hp : TestOn U (cylinder e g (probe c R))) (p : Screen e) :
    (∫ z, reading (readLine e (cutValue U w e) z) c R * fderiv ℝ g z (-p)) -
      (∫ z, response e (cutValue U w p.val) c R z * g z) =
      2 * component U w p.val e (cylinder e g (probe c R)) := by
  simp only [map_neg,mul_neg,integral_neg]
  rw [← probe_work ho hi he hr ht hg hp p,← axial_action ho hi he hr ht hg hp]
  unfold component
  ring

theorem smooth_residual (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (hr : 0 < R) (ht : closedBall c R ⊆ Ioo a b)
    (hh : closedBall y s ⊆ tube U e a b)
    (hu : ∀ p q, mixedCost U w e p q y s (K*‖p‖*‖q‖))
    (hv : 0 < r) (hs : 3*r ≤ s) (p : Screen e) (z : Screen e) (hz : z ∈ closedBall y (2*r)) :
    |fderiv ℝ (smoothScreen (fun u => reading (readLine e (cutValue U w e) u) c R) hv) z p -
      smoothScreen (response e (cutValue U w p.val) c R) hv z| ≤
      2 * rate (Screen e) K * ‖p‖ := by
  have hv' := unit_ball_positive (Screen e)
  obtain ⟨hc,ht'⟩ := translated_test hv z
  have hs' : tsupport (translated z hv) ⊆ closedBall y (3*r) := by
    intro x hx
    exact mem_closedBall.mpr ((dist_triangle x z y).trans (by
      linarith [mem_closedBall.mp (ht' hx),mem_closedBall.mp hz]))
  obtain ⟨hp,hb⟩ := product_test he ((closedBall_subset_closedBall hs).trans hh) hs' hc (probeTest hr ht)
  have hl := hu p.val e (3*r) (by positivity) hs _ hp hb
    (2^Module.finrank ℝ (Screen e) / (r^Module.finrank ℝ (Screen e) * volume.real (ball (0:Screen e) 1)))
    (by positivity) (cylinder_bound (fun x => by
      rw [translated,abs_of_nonneg (pulse_bounds hv _).1]; exact (pulse_bounds hv _).2) c R)
  have hi' := probe_readings he (cut_integrable ho hi e) c R
  rw [(smooth_has_deriv hi' hv z).2]
  change |(∫ x, _ * fderiv ℝ (translated z hv) x (-p)) -
    (∫ x, response e (cutValue U w p.val) c R x * translated z hv x)| ≤ _
  rw [subtract_response ho hi he hr ht hc hp p,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Submodule.norm_coe,he,NonLocalLib.Kernel.Slicing.rate,mul_pow,show (6:ℝ) = 3*2 by norm_num,mul_pow]
  field_simp

#print axioms axial_action
#print axioms subtract_response
#print axioms smooth_residual

end NonLocalLib.Application.P19.BoundedDeformation
