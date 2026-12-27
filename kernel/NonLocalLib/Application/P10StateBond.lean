module

public import NonLocalLib.Application.P10StateLong
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L¹ bond components and scale-independent mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    [m.IsNegInvariant]


/-- One scalar component of a possibly signed matrix or vector kernel. -/
structure Bond (m : Measure X) where
  g : X → ℝ
  meas : Measurable g
  finite : Integrable g m

namespace Bond
variable (b : Bond m)

def size := ∫ z, |b.g z| ∂m

omit [m.IsNegInvariant] [m.IsAddHaarMeasure] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup X] [BorelSpace X] in
theorem nonneg : 0 ≤ b.size := integral_nonneg fun _ => abs_nonneg _

def reverse : Bond m where
  g z := b.g (-z)
  meas := b.meas.comp measurable_neg
  finite := b.finite.comp_neg

omit [m.IsAddHaarMeasure] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem reverse_size : b.reverse.size = b.size :=
  integral_neg_eq_self (fun z => |b.g z|) m

def dilate {e : ℝ} (he : 0 < e) : Bond m where
  g z := (e ^ Module.finrank ℝ X)⁻¹ * b.g (e⁻¹ • z)
  meas := measurable_const.mul (b.meas.comp (measurable_const.smul measurable_id))
  finite := ((integrable_comp_smul_iff m b.g (inv_ne_zero he.ne')).mpr b.finite).const_mul _

omit [m.IsNegInvariant] in
theorem dilate_size {e : ℝ} (he : 0 < e) : (b.dilate he).size = b.size := by
  unfold size
  simp only [dilate,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos he (Module.finrank ℝ X)))]
  rw [integral_const_mul,m.integral_comp_inv_smul_of_nonneg (fun z => |b.g z|) he.le,
    smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero _ he.ne')]

omit [m.IsNegInvariant] in
theorem recenter {e : ℝ} (he : 0 < e) (x : X) (f : X → ℝ) :
    (∫ t, (b.dilate he).g (t-x) * f t ∂m) = ∫ z, b.g z * f (x+e • z) ∂m := by
  rw [← integral_add_left_eq_self (fun t => (b.dilate he).g (t-x) * f t) x]
  simp only [add_sub_cancel_left,dilate,mul_assoc]
  rw [integral_const_mul]
  have h := m.integral_comp_smul_of_nonneg
    (fun z => b.g (e⁻¹ • z) * f (x+z)) e (hR := he.le)
  simpa only [inv_smul_smul₀ he.ne',smul_eq_mul] using h.symm

omit [m.IsNegInvariant] [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem row (Ω : Set X) (x : X) :
    Integrable (fun t => |b.g (t-x)|) (m.restrict Ω) ∧
    (∫ t in Ω, |b.g (t-x)| ∂m) ≤ b.size := by
  have hi := b.finite.abs.comp_sub_right x
  exact ⟨hi.integrableOn,(setIntegral_le_integral hi
    (Eventually.of_forall fun _ => abs_nonneg _)).trans_eq
    (integral_sub_right_eq_self (fun t => |b.g t|) x)⟩

theorem long (Ω : Set X) :
    Bound (m.restrict Ω) (density b.g) (b.size + 1) := by
  have h (f : Bond m) (x : X) := (f.row Ω x).2.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨b.meas.comp (measurable_snd.sub measurable_fst), by have := b.nonneg; positivity,
    fun x => ⟨(b.row Ω x).1,h b x⟩,fun x => ?_⟩
  have e (t : X) : density b.g t x = b.reverse.g (t-x) := by simp [density,reverse]
  simp_rw [e]
  exact ⟨(b.reverse.row Ω x).1,by rw [← b.reverse_size]; exact h b.reverse x⟩

end Bond

end NonLocalLib.Application.P10.Periodic.State
