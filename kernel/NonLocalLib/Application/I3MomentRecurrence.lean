module

public import NonLocalLib.Application.I3MomentUnderIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing on an open set implies a recurrence for the adjacent moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

def Vanish (u : X → ℝ) (Ω : Set X) (d : ℝ) (k : ℕ) (v : X) :=
  ∀ x ∈ Ω, moment u d k v x = 0

theorem recurrence (hu : Gap u Ω) (hd : (n:ℝ) < d-k) (hz : Vanish u Ω d k v)
    (hx : x ∈ Ω) :
    d * moment u (d+2) (k+1) v x = (k:ℝ)*‖v‖^2 * moment u d (k-1) v x := by
  have he : (fun t => moment u d k v (ray x v t)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [(ray_lim x v).eventually (hu.op.mem_nhds hx)] with t ht
    exact hz _ ht
  have hc := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he
  exact sub_eq_zero.mp ((derivative hu hx v hd).unique hc)

theorem first (hu : Gap u Ω) (hd : (n:ℝ) < d) (hz : Vanish u Ω d 0 v) :
    Vanish u Ω (d+2) 1 v := by
  intro x hx
  have h := recurrence hu (by simpa using hd : (n:ℝ) < d-(↑(0:ℕ):ℝ)) hz hx
  have hp : 0 < d := (Nat.cast_nonneg n).trans_lt hd
  simpa [hp.ne'] using h

theorem second (hu : Gap u Ω) (hd : (n:ℝ) < d) (hz : Vanish u Ω d 0 v) (hx : x ∈ Ω) :
    (d+2) * moment u (d+4) 2 v x = ‖v‖^2 * moment u (d+2) 0 v x := by
  have h := recurrence hu (by simp;linarith : (n:ℝ) < d+2-(↑(1:ℕ):ℝ))
    (first hu hd hz) hx
  simpa [show d+2+2 = d+4 by ring] using h

end NonLocalLib.Application.I3.Moment
