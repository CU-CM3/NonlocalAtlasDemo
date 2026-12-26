module

public import NonLocalLib.Application.F5SlabStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, derivative cost of a smooth cut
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

def slice (f : X → ℝ) (a t d : ℝ) (z : X) := slowStep a ((f z-t)/d)

def pitch (f : X → ℝ) (a t d : ℝ) (z : X) :=
  stripKernel a ((f z-t)/d)/stripMass a/d

theorem slice_smooth (hf : ContDiff ℝ 1 f) (a t d : ℝ) : ContDiff ℝ 1 (slice f a t d) :=
  (slow_smooth a).comp ((hf.sub contDiff_const).div_const _)

theorem slice_deriv (hf : ContDiff ℝ 1 f) (a t d : ℝ) (z v : X) :
    fderiv ℝ (slice f a t d) z v = pitch f a t d z * fderiv ℝ f z v := by
  have hg := (((hf.differentiable one_ne_zero z).hasFDerivAt.sub_const t).fun_const_smul d⁻¹)
  have hh := (slow_deriv a (d⁻¹*(f z-t))).hasFDerivAt.comp z hg
  have hfun : slice f a t d = slowStep a ∘ (fun y => d⁻¹ • (f y-t)) := by
    ext y
    simp [slice,div_eq_inv_mul]
  rw [hfun,hh.fderiv,ContinuousLinearMap.comp_apply]
  change (d⁻¹ * fderiv ℝ f z v) * (stripKernel a (d⁻¹ * (f z-t))/stripMass a) = _
  rw [pitch,div_eq_inv_mul (f z-t),div_eq_inv_mul _ d]
  ring

def price (f : X → ℝ) (W : X → X) (z : X) :=
  ‖fderiv ℝ f z‖ - fderiv ℝ f z (W z)

theorem price_nn (hw : Field Ω W) (f : X → ℝ) (z : X) : 0 ≤ price f W z :=
  sub_nonneg.mpr ((le_abs_self _).trans (((fderiv ℝ f z).le_opNorm (W z)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hw.bound z))))

theorem pitch_cost (hw : Field Ω W) (hv : Field Ω V)
    (ha : 0 < a) (hd : 0 < d) (t : ℝ) (z : X) (f : X → ℝ) :
    pitch f a t d z * (fderiv ℝ f z (V z) - fderiv ℝ f z (W z)) ≤
      ({y | f y ≤ t+(1+2*a)*d}.indicator (price f W) z -
        {y | f y ≤ t}.indicator (price f W) z)/d := by
  have hm := zero_lt_one.trans_le (strip_mass ha)
  have hb : 0 < 1+2*a := by positivity
  by_cases ht : f z ≤ t
  · have hu : f z ≤ t+(1+2*a)*d := by linarith [mul_pos hb hd]
    simp [pitch,kernel_zero ha (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le),ht,hu]
  by_cases hu : f z ≤ t+(1+2*a)*d
  · simp only [indicator_of_mem (show z ∈ {y | f y ≤ t+(1+2*a)*d} from hu),
      indicator_of_notMem (show z ∉ {y | f y ≤ t} from ht),sub_zero]
    have hx : 0 ≤ pitch f a t d z := div_nonneg (div_nonneg (kernel_nn _ _) hm.le) hd.le
    have hk : pitch f a t d z ≤ 1/d :=
      div_le_div_of_nonneg_right ((div_le_one hm).mpr ((kernel_le a _).trans (strip_mass ha))) hd.le
    have hh : fderiv ℝ f z (V z) - fderiv ℝ f z (W z) ≤ price f W z := by
      apply sub_le_sub _ le_rfl
      exact (le_abs_self _).trans (((fderiv ℝ f z).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv.bound z)))
    exact (mul_le_mul_of_nonneg_left hh hx).trans ((mul_le_mul_of_nonneg_right hk (price_nn hw f z)).trans_eq (by ring))
  have hk : 1+2*a ≤ (f z-t)/d := (le_div_iff₀ hd).mpr (by linarith)
  simp [pitch,kernel_end ha hk,ht,hu]

#print axioms pitch_cost

end NonLocalLib.Application.F5.ClassicalArea
