module
public import NonLocalLib.Kernel.PulsePoint
public import NonLocalLib.Kernel.PulseScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common Lipschitz estimate on sets of bounded upper density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

theorem screening.to_average (h : screening f x s K) (hi : Integrable f volume)
    (hx : screenPoint f x) (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) :
    |f x - smoothScreen f hr x| ≤ 4 * rate E K * r := by
  refine le_of_tendsto ((hx.limit hr).sub_const _).abs (Eventually.of_forall fun n => ?_)
  exact (h.step hi hK hr hs n).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (mul_nonneg (by norm_num) (rate_nonneg E hK)))

theorem screening.local_pair (hx : screening f x s K) (hy : screening f y s K)
    (hi : Integrable f volume) (h1 : screenPoint f x) (h2 : screenPoint f y)
    (hK : 0 ≤ K) (hs : 3*dist y x ≤ s) :
    |f y - f x| ≤ 9 * rate E K * dist y x := by
  by_cases he : y = x
  · simp [he]
  have hr := dist_pos.mpr he
  have ha := hx.to_average hi h1 hK hr hs
  have hb := hy.to_average hi h2 hK hr hs
  have hc := hx.oscillation hi hK hr hs (y:=y) (by rw [mem_closedBall]; linarith)
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

#print axioms screening.to_average
#print axioms screening.local_pair

end NonLocalLib.Kernel.Slicing
