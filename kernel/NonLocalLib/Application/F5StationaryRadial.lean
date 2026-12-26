module

public import NonLocalLib.Application.F5StationaryRoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, radial weights and compact support
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def rarg (x : X) (r : ℝ) (y : X) := (r^2)⁻¹*‖y-x‖^2

def radial (x : X) (r : ℝ) := roof ∘ rarg x r

def speed (x : X) (r : ℝ) := roofSlope ∘ rarg x r

def spread (x : X) (r : ℝ) (y : X) := 2*rarg x r y * speed x r y

def rate (x : X) (r : ℝ) : X → ℝ := (1-(n:ℝ)) • radial x r + spread x r

theorem rarg_smooth (x : X) (r : ℝ) : ContDiff ℝ 2 (rarg x r) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem radial_smooth (x : X) (r : ℝ) : ContDiff ℝ 2 (radial x r) :=
  roof_smooth.comp (rarg_smooth _ _)

theorem speed_smooth (x : X) (r : ℝ) : ContDiff ℝ 1 (speed x r) :=
  roofSlope_smooth.comp ((rarg_smooth _ _).of_le (by norm_num))

theorem spread_smooth (x : X) (r : ℝ) : ContDiff ℝ 1 (spread x r) :=
  (contDiff_const.mul ((rarg_smooth _ _).of_le (by norm_num))).mul (speed_smooth _ _)

theorem radial_nn (x y : X) (r : ℝ) : 0 ≤ radial x r y := roof_nn _

theorem speed_nn (x y : X) (r : ℝ) : 0 ≤ speed x r y := roofSlope_nn _

theorem rarg_large (hr : 0 < r) (hy : y ∉ closedBall x r) : 1 ≤ rarg x r y := by
  rw [rarg,le_inv_mul_iff₀ (by positivity),mul_one]
  exact pow_le_pow_left₀ hr.le (le_of_lt (by simpa [dist_eq_norm] using hy)) _

theorem radial_out (hr : 0 < r) (hy : y ∉ closedBall x r) : radial x r y = 0 :=
  roof_outer (rarg_large hr hy)

theorem speed_out (hr : 0 < r) (hy : y ∉ closedBall x r) : speed x r y = 0 :=
  roofSlope_outer (rarg_large hr hy)

theorem speed_in (hr : 0 < r) (hy : y ∈ closedBall x (r/2)) : speed x r y = 1 := by
  apply roofSlope_inner
  rw [rarg,inv_mul_lt_iff₀ (by positivity)]
  have hh : ‖y-x‖ ≤ r/2 := by simpa [dist_eq_norm] using hy
  linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_pos_of_pos hr]

theorem spread_out (hr : 0 < r) (hy : y ∉ closedBall x r) : spread x r y = 0 := by
  rw [spread,speed_out hr hy,mul_zero]

theorem supported_ball (ho : ∀ y ∉ closedBall x r, f y = 0) :
    tsupport f ⊆ closedBall x r :=
  closure_minimal (fun _ hy => Classical.byContradiction fun h => hy (ho _ h)) isClosed_closedBall

theorem weight_supported (hf : ContDiff ℝ 1 f) (ho : ∀ y ∉ closedBall x r, f y = 0) :
    WeightFn f := by
  have ht : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (supported_ball ho)
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuous hf.continuous
  exact ⟨hf,max C 1,zero_lt_one.trans_le (le_max_right _ _),
    fun y => (hC y).trans (le_max_left _ _)⟩

theorem radial_weight (x : X) (hr : 0 < r) : WeightFn (radial x r) :=
  weight_supported ((radial_smooth _ _).of_le (by norm_num)) (fun _ hy => radial_out hr hy)

theorem speed_weight (x : X) (hr : 0 < r) : WeightFn (speed x r) :=
  weight_supported (speed_smooth _ _) (fun _ hy => speed_out hr hy)

theorem spread_weight (x : X) (hr : 0 < r) : WeightFn (spread x r) :=
  weight_supported (spread_smooth _ _) (fun _ hy => spread_out hr hy)

theorem rate_weight (x : X) (hr : 0 < r) : WeightFn (rate x r) :=
  ((radial_weight x hr).scale _).add (spread_weight _ hr)

#print axioms rate_weight

end NonLocalLib.Application.F5.ClassicalArea
