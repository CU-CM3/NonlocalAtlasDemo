module
public import NonLocalLib.Kernel.VerticalWindow
public import NonLocalLib.Kernel.RationalSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting an interval between two jump heights by countably many vertical probes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {a b r t s l h : ℝ} {v w : ℝ → ℝ}

def reading (v : ℝ → ℝ) (c r : ℝ) := ∫ t, v t * probe c r t

theorem reading_neg (v : ℝ → ℝ) (c r : ℝ) :
    reading (fun t => -v t) c r = -reading v c r := by
  simp only [reading,neg_mul,integral_neg]

theorem rational_probe (ht : t < s) :
    ∃ c r : ℚ, (0:ℝ) < r ∧ s-t ≤ 8*r ∧ closedBall (c:ℝ) r ⊆ Ioo t s := by
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (show (2*t+s)/3 < (t+2*s)/3 by linarith)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show (s-t)/8 < (s-t)/4 by linarith)
  refine ⟨c,r,by linarith,by linarith,fun x hx => ?_⟩
  rw [mem_closedBall,Real.dist_eq,abs_le] at hx
  exact ⟨by linarith,by linarith⟩

theorem reading_integrable (hi : Integrable v volume) (c r : ℝ) :
    Integrable (fun t => v t * probe c r t) volume :=
  hi.mul_bdd (probe_smooth c r).continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => (show ‖probe c r t‖ ≤ 1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (probe_bound c r t).1]; exact (probe_bound c r t).2))

theorem probe_gap {c : ℝ} (hr : 0 < r) (ht : closedBall c r ⊆ Ioo t s)
    (hi : Integrable v volume) (hj : Integrable w volume)
    (hv : ∀ᵐ u ∂volume, u ∈ Ioo t s → h < v u)
    (hw : ∀ᵐ u ∂volume, u ∈ Ioo t s → w u < l) :
    (h-l) * (r * hatMass) ≤ reading v c r - reading w c r := by
  have hp := ((probe_smooth c r).continuous.integrable_of_hasCompactSupport
    (μ:=volume) (probe_compact c hr))
  rw [← probe_mass c hr,← integral_const_mul,reading,reading,
    ← integral_sub (reading_integrable hi c r) (reading_integrable hj c r)]
  apply integral_mono_ae (hp.const_mul _) ((reading_integrable hi _ _).sub (reading_integrable hj _ _))
  filter_upwards [hv,hw] with u hu hu'
  change (h-l) * probe c r u ≤ v u * probe c r u - w u * probe c r u
  by_cases hp : probe c r u = 0
  · simp [hp]
  have hx := ht (probe_support c hr (subset_tsupport _ hp))
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (hu hx).le (hu' hx).le) (probe_bound _ _ _).1

#print axioms reading_neg
#print axioms rational_probe
#print axioms reading_integrable
#print axioms probe_gap

end NonLocalLib.Kernel.Slicing
