module
public import NonLocalLib.Application.P19RadialFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Controlling a macroscopic shift by the physical horizon
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel NonLocalLib.Kernel.Observation
open scoped Classical
variable {n : ℕ} {R δ t K a β : ℝ}
local notation "X" => Space n
variable {D : Set (Space n)} {u : Space n → Space n} {J f : ℝ → ℝ}
variable {μ : Measure (Space n)} [IsFiniteMeasure μ] {m : ℕ}
variable [IsFiniteMeasure (volume.restrict D)]

theorem integrated_chain (he : MeasurePreserving Neg.neg μ μ)
    (hD : MeasurableSet D) (hm : Measurable u) (hz : ZeroOff D u)
    (hd : 0 < δ) (hf : Cohesive f) (hp : 0 < m) :
    (∫ ξ, bodyInt D (fee (m*δ) f u) ξ ∂μ) ≤
      m * (2 * ∫ ξ, bodyInt D (fee δ f u) ξ ∂μ) := by
  have hi := (fee_int (μ := μ) (D := D) hd hf hm).2
  have hj : Integrable (fun ξ => bodyInt D (fee δ f u) (-ξ)) μ :=
    he.integrable_comp_of_integrable hi
  have hh := (fee_int (μ := μ) (D := D) (mul_pos (Nat.cast_pos.mpr hp) hd) hf hm).2
  have heq : (∫ ξ, bodyInt D (fee δ f u) (-ξ) ∂μ) = ∫ ξ, bodyInt D (fee δ f u) ξ ∂μ :=
    he.integral_comp (MeasurableEquiv.neg X).measurableEmbedding (bodyInt D (fee δ f u))
  refine (integral_mono hh ((hi.add hj).const_mul (m:ℝ))
    (body_chain hD hm hz hd hf hp)).trans_eq ?_
  rw [integral_const_mul,integral_add' hi hj,heq,two_mul]

/-- The constant has no inverse power of the horizon. We compare a
macroscopic displacement with its chain of short bonds before using
the essential bound to estimate a quadratic increment. -/
theorem macro_increment [NeZero n] (hD : MeasurableSet D)
    (hd : 0 < δ) (hf : Cohesive f) (hJ : Influence n J)
    (hp : 0 < m) (hl : m * δ ≤ 1) (U : Field D)
    (hu : ∀ᵐ x, ‖extension U x‖ ≤ R) :
    fieldError (bonds n J) D direction (m*δ) (extension U) ≤
      (1+4*R^2) / f 1 * (2 * omega n * PD δ J f U) * (m*δ) := by
  have := finite_bonds hJ
  have hx := hf.positive 1 one_pos
  have hc := axial_energy (D := D) (mul_pos (Nat.cast_pos.mpr hp) hd) hl hf
    (ext_meas hD U) hu (bonds_size n J)
  have hq := integrated_chain (bonds_even n J) hD (ext_meas hD U) (ext_zero U) hd hf hp
  refine (hc.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq ?_
  rw [pd_formula hD hd hf hJ U]
  have hw := omega_pos n
  field_simp

#print axioms integrated_chain
#print axioms macro_increment

end NonLocalLib.Application.P19.Horizon
