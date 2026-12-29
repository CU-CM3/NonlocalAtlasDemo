module
public import NonLocalLib.Application.P19Softening
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Simultaneously prescribing the Lamé moduli and surface toughness
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Calibration
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P18P19.BondFlow
variable {a b s t : ℝ} {d k : ℕ}
open NonLocalLib.Kernel.Slicing

def initialSlope (d : ℕ) (μ : ℝ) := μ * (d+2:ℝ) * (d+1:ℝ)
def plateau (d k : ℕ) (G : ℝ) := G * omega d * (d+1:ℝ) / (2 * omega k)

theorem cutoff_moment (d : ℕ) : radialMass d cutoff = 1 / (d+1:ℝ) := by
  have he : radialMass d cutoff = ∫ t in Ioo (0:ℝ) 1, t^d := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp [cutoff,ht.2]
  rw [he,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_pow]
  simp

theorem coefficients (d k : ℕ) (μ G : ℝ) :
    initialSlope d μ * radialMass d cutoff / (d+2:ℝ) = μ ∧
    2 * omega k / omega d * plateau d k G * radialMass d cutoff = G := by
  have hd := omega_pos d
  have hk := omega_pos k
  rw [cutoff_moment,initialSlope,plateau]
  constructor <;> field_simp

-- claim: P19-t5-2@2
/-- Simultaneous realization in (5.7)–(5.8). The explicit potential is
smooth, has a single change of curvature on the positive strain axis,
and the force fits the Lipschitz evolution theory. -/
theorem calibrated (d k : ℕ) {μ G : ℝ} (hμ : 0 < μ) (hG : 0 < G) :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (p : Profile), Material cutoff f 1 a b ∧
      0 < ballInfluence d cutoff ∧ ContDiff ℝ ⊤ f ∧ (∀ r, p.value r = f (r^2)) ∧
      (∃ C, LipschitzWith C p.d) ∧
      (∀ r, HasDerivAt p.d (tangent a b r) r ∧
        (0 < tangent a b r ↔ r^2 < b/(2*a)) ∧
        (tangent a b r = 0 ↔ r^2 = b/(2*a)) ∧
        (tangent a b r < 0 ↔ b/(2*a) < r^2)) ∧
      a * radialMass d cutoff / (d+2:ℝ) = μ ∧
      2 * omega k / omega d * b * radialMass d cutoff = G := by
  have ha : 0 < initialSlope d μ := by unfold initialSlope; positivity
  have hb : 0 < plateau d k G := by
    have hd := omega_pos d
    have hk := omega_pos k
    unfold plateau
    positivity
  exact ⟨_,_,_,profile ha hb,material ha hb,cutoff_pos d,law_smooth _ _,fun _ => rfl,
    ⟨_,force_lipschitz ha hb⟩,fun r => ⟨force_derivative ha hb r,softening ha hb r⟩,
    coefficients d k μ G⟩

#print axioms cutoff_moment
#print axioms coefficients
#print axioms calibrated

end NonLocalLib.Application.P19.Calibration
