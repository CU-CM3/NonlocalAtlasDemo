module
public import NonLocalLib.Application.P19ProbeWork
public import NonLocalLib.Application.P19FullCost
public import NonLocalLib.Kernel.SlopeProbe
public import NonLocalLib.Kernel.FlowTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Controlling the transverse response by the diagonal part of the strain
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

theorem product_test (he : ‖e‖ = 1)
    (hh : closedBall y s ⊆ tube U e a b) (hs : tsupport g ⊆ closedBall y s)
    (hg : ContDiff ℝ 1 g) (q : NonLocalLib.Kernel.SliceLimit.Test (Icc a b)) :
    TestOn U (cylinder e g q.φ) ∧
      ∀ x, cylinder e g q.φ x ≠ 0 → screenMap e x ∈ closedBall y s := by
  have hc : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hs
  obtain ⟨hk,hi'⟩ := cylinder_support he q hc (hs.trans hh)
  exact ⟨⟨cylinder_smooth q hg,hk,hi'⟩,fun _ h =>
    hs (subset_tsupport _ (left_ne_zero_of_mul h))⟩

theorem response_flow (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (hr : 0 < R) (ht : closedBall c R ⊆ Ioo a b)
    (hH : 0 ≤ H) (hh' : ∀ t, |deriv hat t| ≤ H)
    (hh : closedBall y s ⊆ tube U e a b)
    (hu : ∀ p q, mixedCost U w e p q y s (K*‖p‖*‖q‖)) (p : Screen e) :
    flow (response e (cutValue U w p.val) c R) y p s (K*H*‖p‖*‖p‖/R) := by
  intro t ht₀ hts g hg hs M hM hgm
  let q := slopeTest hr ht
  obtain ⟨hp,hb⟩ := product_test he ((closedBall_subset_closedBall hts).trans hh) hs hg q
  have hcost := hu p.val p.val _ ht₀ hts _ hp hb (M*(H/R)) (by positivity) (by
    intro x
    rw [cylinder,abs_mul]
    exact mul_le_mul (hgm _) (slope_bound hh' _ _ hr) (abs_nonneg _) hM)
  obtain ⟨hk,ha⟩ := cut_work ho hi hp p.val p.val
  rw [readings_action he hg q p hk] at ha
  have heq : component U w p.val p.val (cylinder e g q.φ) =
      ∫ z, response e (cutValue U w p.val) c R z * fderiv ℝ g z (-p) := by
    simp only [component,map_neg,mul_neg,integral_neg]
    change _ = -(∫ z, (∫ t, readLine e (cutValue U w p.val) z t * q.φ t) * fderiv ℝ g z p)
    rw [← ha]
    ring
  rw [heq,Submodule.norm_coe] at hcost
  exact hcost.trans_eq (by ring)

#print axioms product_test
#print axioms response_flow

end NonLocalLib.Application.P19.BoundedDeformation
