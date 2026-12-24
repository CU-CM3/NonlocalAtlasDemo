module

public import NonLocalLib.Application.P12
public import NonLocalLib.Kernel.PIMPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P12Energy
open NonLocalLib.Application.P12 NonLocalLib.Kernel.Trajectory Set

-- claim: P12-t5@1
/-- Theorem 5, (58)–(61). For the reconstructed L² trajectory, assume
a nonnegative differentiable strain energy and the sampling error estimate
(60). Derive the energy inequality by differentiating the total energy
and integrating through its possible zeros. The spatial proof of (60)
and construction of the reconstruction are not included. -/
theorem spatialEnergy {d : ℕ} {D : Set (Space d)} (P : P12.Field D → ℝ)
    {u v a b σ g : ℝ → P12.Field D} {T t ε C : ℝ}
    (ht : t ∈ Icc 0 T) (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ContinuousOn b (Icc 0 T)) (hc : ContinuousOn σ (Icc 0 T))
    (hr : ∀ s ∈ Icc 0 T, ‖σ s‖ ≤ C / ε ^ (3 / 2 : ℝ))
    (hm : Motion 1 T (fun s => b s + σ s) P u v a g) :
    total 1 P u v t ≤
      (√(total 1 P u v 0) + T*C / ε ^ (3 / 2 : ℝ) + ∫ s in (0 : ℝ)..T, ‖b s‖)^2 := by
  rw [mul_div_assoc]
  have hv : ContinuousOn v (Icc 0 T) :=
    fun s hs => (hm.acceleration s hs).continuousWithinAt
  apply NonLocalLib.Kernel.PIMPower.withError ht (by positivity) hv hb hc hr _ (fun s hs => hm.power hs)
  intro s hs
  unfold total
  linarith [hm.nonneg s hs]
#print axioms spatialEnergy

end NonLocalLib.Application.P12Energy
