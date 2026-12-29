module
public import NonLocalLib.Kernel.ScreenBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical probes of arbitrary width with constant derivative budget
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

def hat : ℝ → ℝ := bubble ℝ zero_lt_one
def hatMass := ∫ x, hat x
def hatCost := ∫ x, |deriv hat x|
def probe (a r t : ℝ) := hat (r⁻¹ * (t-a))

theorem hat_smooth : ContDiff ℝ 1 hat := (bubble ℝ zero_lt_one).contDiff
theorem hatMass_pos : 0 < hatMass := (bubble ℝ zero_lt_one).integral_pos
theorem hatCost_nonneg : 0 ≤ hatCost := integral_nonneg fun _ => abs_nonneg _
theorem probe_bound (a r t : ℝ) : 0 ≤ probe a r t ∧ probe a r t ≤ 1 :=
  ⟨(bubble ℝ zero_lt_one).nonneg,(bubble ℝ zero_lt_one).le_one⟩
theorem probe_smooth (a r : ℝ) : ContDiff ℝ 1 (probe a r) :=
  hat_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

variable {r : ℝ}
theorem probe_support (a : ℝ) (hr : 0 < r) :
    tsupport (probe a r) ⊆ closedBall a r := by
  refine closure_minimal ?_ isClosed_closedBall
  intro t ht
  have hx := subset_tsupport hat (show r⁻¹ * (t-a) ∈ Function.support hat from ht)
  rw [hat,ContDiffBump.tsupport_eq,mem_closedBall,dist_zero_right,Real.norm_eq_abs,
    abs_mul,abs_inv,abs_of_pos hr] at hx
  rw [mem_closedBall,Real.dist_eq]
  simpa [bubble] using (inv_mul_le_iff₀ hr).mp hx

theorem probe_compact (a : ℝ) (hr : 0 < r) : HasCompactSupport (probe a r) :=
  (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _) (probe_support a hr)

theorem probe_scale (g : ℝ → ℝ) (a : ℝ) (hr : 0 < r) :
    (∫ t, g (r⁻¹ * (t-a))) = r * ∫ t, g t := by
  have he := integral_sub_right_eq_self (μ:=volume) (fun t : ℝ => g (r⁻¹ • t)) a
  change (∫ t : ℝ, g (r⁻¹ • (t-a))) = _
  rw [he,Measure.integral_comp_smul_of_nonneg volume g r⁻¹ (hR:=by positivity),
    Module.finrank_self,pow_one,inv_inv,smul_eq_mul]

theorem probe_mass (a : ℝ) (hr : 0 < r) : (∫ t, probe a r t) = r * hatMass :=
  probe_scale hat a hr

theorem probe_deriv (a r t : ℝ) :
    deriv (probe a r) t = deriv hat (r⁻¹ * (t-a)) * r⁻¹ := by
  have he := ((hasDerivAt_id' t).sub_const a).const_mul r⁻¹
  rw [mul_one] at he
  exact ((hat_smooth.differentiable one_ne_zero _).hasDerivAt.comp t he).deriv

theorem probe_cost (a : ℝ) (hr : 0 < r) : (∫ t, |deriv (probe a r) t|) = hatCost := by
  simp only [probe_deriv,abs_mul,abs_inv,abs_of_pos hr]
  rw [integral_mul_const,probe_scale (fun t => |deriv hat t|) a hr]
  unfold hatCost
  field_simp

#print axioms hat_smooth
#print axioms hatMass_pos
#print axioms hatCost_nonneg
#print axioms probe_bound
#print axioms probe_smooth
#print axioms probe_support
#print axioms probe_compact
#print axioms probe_scale
#print axioms probe_mass
#print axioms probe_deriv
#print axioms probe_cost

end NonLocalLib.Kernel.Slicing
