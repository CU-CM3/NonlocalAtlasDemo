module
public import NonLocalLib.Kernel.PhaseWeakField
public import NonLocalLib.Kernel.PhaseLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cut-off energy of one bond direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {k : ℕ} {U : Set E}
    {u v : E → ℝ} {G F : E → E} {h ε η : ℝ}

def gap (u : E → ℝ) (e : E) (h : ℝ) (x : E) := min ((u (x+h • e) - u x)^2 / h) 1

def elastic (v : E → ℝ) (G : E → E) (x : E) := (1-v x)^2 * ‖G x‖^2

theorem WeakField.gap_int (H : WeakField u G) (e : E) (hh : 0 < h) :
    Integrable (gap u e h) := by
  have hi := (((H.square.comp_add_right (h • e)).add H.square).const_mul 2).div_const h
  refine hi.mono_nonneg ?_ (.of_forall fun _ => le_min (by positivity) zero_le_one) ?_
  · exact (((((H.meas.comp (measurable_id.add_const (h • e))).sub H.meas).pow_const 2).div_const h).min measurable_const).aestronglyMeasurable
  refine .of_forall fun x => (min_le_left _ _).trans ?_
  change (u (x+h • e) - u x)^2 / h ≤ 2 * (u (x+h • e)^2 + u x ^ 2) / h
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u (x+h • e) + u x)]) hh.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projection_square (he : ‖e‖ = 1) (p : E) : ⟪p,e⟫ ^ 2 ≤ ‖p‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [he] using abs_real_inner_le_norm p e) _

theorem WeakField.elastic_int (H : WeakField u G) (V : WeakField v F)
    (hv : ∀ᵐ x ∂volume, v x ∈ Icc (0:ℝ) 1) : Integrable (elastic v G) := by
  refine H.energy.mono_nonneg ?_ (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  · exact (((measurable_const.sub V.meas).pow_const 2).mul
      (H.grad.norm.pow_const 2)).aestronglyMeasurable
  filter_upwards [hv] with x hx
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sub_nonneg.mpr hx.2)
    (sub_le_self _ hx.1))

#print axioms WeakField.gap_int
#print axioms projection_square
#print axioms WeakField.elastic_int

end NonLocalLib.Kernel.PhaseField
