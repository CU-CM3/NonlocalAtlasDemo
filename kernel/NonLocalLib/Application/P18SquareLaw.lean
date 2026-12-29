module
public import NonLocalLib.Application.P18Antiplane
public import NonLocalLib.Kernel.ScalarLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · A half-line cohesive law on physical elongations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

def sample (he : 0 < ε) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K) : Radial :=
  ⟨ε,he,1,one_pos,J,hj,K,hJ⟩

def squareLaw (H : Law f p a b) : Profile where
  value r := f (r^2)
  d r := p (r^2)*(2*r)
  M := 2*a
  pos := mul_nonneg (by norm_num) H.pos.le
  zero := by simp [H.origin]
  nonneg r := H.nonneg (sq_nonneg r)
  derivative r := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (hasDerivAt_id' r).pow 2
    exact (H.derivative _ (sq_nonneg r)).comp_hasDerivAt (h := fun x : ℝ => x^2) r h (.of_forall fun _ => sq_nonneg _)
  measurable := (H.measurableSlope.comp (measurable_id.pow_const (2:ℕ))).mul
    (measurable_const.mul measurable_id)
  growth r := by
    obtain ⟨h₁,h₂,_⟩ := H.slope_bound (sq_nonneg r)
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

theorem radial_bound (k : Radial) : 0 ≤ k.upper :=
  le_trans (k.magnitude 0 ⟨le_rfl,zero_le_one⟩).1 (k.magnitude 0 ⟨le_rfl,zero_le_one⟩).2

theorem radial_data (k : Radial) : ∀ r ∈ Ico (0:ℝ) 1, k.J r ∈ Icc 0 k.upper :=
  fun r h => k.magnitude r ⟨h.1,h.2.le⟩

#print axioms radial_bound
#print axioms radial_data

end NonLocalLib.Application.P18.ScalarSections
