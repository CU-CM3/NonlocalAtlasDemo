module
public import NonLocalLib.Kernel.CylinderWork
public import NonLocalLib.Application.P19ProbeWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform probe estimates from the symmetric derivative and the essential bound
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

def fieldCost (e : Body d) (K L : ℝ) : ℝ :=
  2*K + (2^Module.finrank ℝ (Screen e) * volume.real (ball (0:Screen e) 1)) * L * hatCost

theorem screening_probe (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (hL : 0 ≤ L) (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ L)
    (hr : 0 < r) (ht : closedBall c r ⊆ Ioo a b)
    (hh : closedBall y s ⊆ tube U e a b) (hu : ∀ p, uniformCost U w e p y s (K * ‖p‖)) :
    screening (fun z => reading (readLine e (cutValue U w e) z) c r) y s (fieldCost e K L) := by
  intro v hv hv' g hg hs M hM hgm p
  have hc : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hs
  obtain ⟨hk,hi'⟩ := cylinder_support he (probeTest hr ht) hc
    (hs.trans ((closedBall_subset_closedBall hv').trans hh))
  let φ := cylinder e g (probe c r)
  have hp : TestOn U φ := ⟨cylinder_smooth (probeTest hr ht) hg,hk,hi'⟩
  have hb' (x) (hx : φ x ≠ 0) : screenMap e x ∈ closedBall y v :=
    hs (subset_tsupport _ (left_ne_zero_of_mul hx))
  have hm := hu p.val v hv hv' φ hp hb' M hM (cylinder_bound hgm c r)
  rw [← probe_work ho hi he hr ht hg hp p]
  have hd := cut_work ho hi hp p.val e
  have hvv := cylinder_cost he hr ht hg hs hgm (cut_bound ho hL hb p.val) hd.1
  rw [← hd.2] at hvv
  have ha := hvv.trans (mul_le_mul_of_nonneg_right (closed_upper hv y)
    (by have := hatCost_nonneg; positivity))
  have hx : work U w φ e p.val = -(2 * component U w p.val e φ) - work U w φ p.val e := by
    unfold component; ring
  rw [hx]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) ha).trans_eq ?_
  rw [Submodule.norm_coe,fieldCost]
  ring

#print axioms screening_probe

end NonLocalLib.Application.P19.BoundedDeformation
