module
public import NonLocalLib.Kernel.ProbeReadings
public import NonLocalLib.Application.P19AllCharges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Horizontal action of the mixed distribution on a cylinder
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

def cutValue (U : Set (Body d)) (w : Body d → Body d) (p : Body d) :=
  U.indicator (fun x => ⟪w x,p⟫)

theorem cut_integrable (ho : IsOpen U) (hi : IntegrableOn w U) (p : Body d) :
    Integrable (cutValue U w p) volume :=
  (show IntegrableOn (fun x => ⟪w x,p⟫) U volume from Integrable.inner_const (𝕜:=ℝ) hi p).integrable_indicator ho.measurableSet

theorem cut_bound (ho : IsOpen U) (hL : 0 ≤ L)
    (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ L) (p : Body d) :
    ∀ᵐ x ∂volume, |cutValue U w p x| ≤ L * ‖p‖ := by
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hb] with x hx
  by_cases h : x ∈ U
  · rw [cutValue,indicator_of_mem h]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx h) (norm_nonneg _))
  rw [cutValue,indicator_of_notMem h,abs_zero]
  positivity

theorem cut_work (ho : IsOpen U) (hi : IntegrableOn w U) (ht : TestOn U φ)
    (p q : Body d) : Integrable (fun x => cutValue U w p x * fderiv ℝ φ x q) volume ∧
      work U w φ p q = ∫ x, cutValue U w p x * fderiv ℝ φ x q := by
  have he : (fun x => cutValue U w p x * fderiv ℝ φ x q) =
      U.indicator (fun x => ⟪w x,p⟫ * fderiv ℝ φ x q) := by
    ext x
    by_cases h : x ∈ U <;> simp [cutValue,h]
  rw [he,integral_indicator ho.measurableSet]
  exact ⟨(local_integrable hi ht.diff ht.compact p q).integrable_indicator ho.measurableSet,rfl⟩

theorem probe_work (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (hr : 0 < r) (ht : closedBall c r ⊆ Ioo a b) (hg : ContDiff ℝ 1 g)
    (hv : TestOn U (cylinder e g (probe c r))) (p : Screen e) :
    work U w (cylinder e g (probe c r)) e p.val =
      ∫ z, reading (readLine e (cutValue U w e) z) c r * fderiv ℝ g z p := by
  obtain ⟨hk,ha⟩ := cut_work ho hi hv e p.val
  exact ha.trans (readings_action he hg (probeTest hr ht) p hk)

#print axioms cut_integrable
#print axioms cut_bound
#print axioms cut_work
#print axioms probe_work

end NonLocalLib.Application.P19.BoundedDeformation
