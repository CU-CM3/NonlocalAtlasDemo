module

public import NonLocalLib.Application.F4GradientCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the exterior increment bound

Moving the increment from the data to the kernel gives a factor of
the displacement rather than a negative power of it. Evenness handles
the other half of the centered second difference.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

variable {p : Space n → ℝ}

theorem moved_increment (hen : Envelope K W) (hp : p ∈ K)
    (hc : ShiftControl K d L) (hd : 0 < d) (hh : ‖h‖ < d/2)
    (hm : Measurable f) (hb : ∀ z, |f z| ≤ B)
    (hz : ∀ z, ‖z‖ < d → f z = 0 ∧ f (z+h) = 0) :
    Integrable (fun z => p z * inc f h z) ∧
    |∫ z, p z * inc f h z| ≤ B*(L*‖h‖) := by
  let F (z : X) := p z * f z
  let G (z : X) := p z * f (z+h)
  have hF : Integrable F := far_term_integrable hen hp hd hm hb (fun z h' => (hz z h').1)
  have hG : Integrable G := far_term_integrable hen hp hd
    (hm.comp (measurable_id.add measurable_const)) (fun z => hb (z+h))
    (fun z h' => (hz z h').2)
  have heq : (fun z => p z * inc f h z) = fun z => G z - F z := by
    ext z
    simp [F,G,inc,mul_sub]
  rw [heq]
  refine ⟨hG.sub hF,?_⟩
  have hG' : Integrable (fun z => G (z-h)) := hG.comp_sub_right h
  rw [integral_sub hG hF,← integral_sub_right_eq_self G h,
    ← integral_sub hG' hF,← Real.norm_eq_abs]
  have hi := (change_integrable hen hp hd hh).const_mul B
  have hB := (abs_nonneg _).trans (hb 0)
  have hle : ∀ z, ‖G (z-h)-F z‖ ≤ B*changeCost p d h z := by
    intro z
    simp only [G,F,sub_add_cancel,← sub_mul,Real.norm_eq_abs,abs_mul,abs_sub_comm
      (p (z-h)) (p z),changeCost]
    split
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    next h' =>
      rw [(hz z (lt_of_not_ge h')).1,abs_zero,mul_zero,mul_zero]
  have hnorm := (norm_integral_le_integral_norm (fun z => G (z-h)-F z)).trans
    (integral_mono (hG'.sub hF).norm hi hle)
  rw [integral_const_mul] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hc.cost hp hh) hB)

theorem moved_linear (hen : Envelope K W) (hp : p ∈ K)
    (hc : ShiftControl K d L) (hd : 0 < d) (hh : ‖h‖ < d/2)
    (hm : Measurable u) (hb : ∀ z, |u z| ≤ B)
    (hz : ∀ z, ‖z‖ < d → u (x+z) = 0 ∧ u (x+z+h) = 0) :
    |linear p (inc u h) x| ≤ 2*B*L*‖h‖ := by
  have h₀ : inc u h x = 0 := by
    have h' := hz 0 (by simpa using hd)
    simp only [add_zero] at h'
    rw [inc,h'.1,h'.2,sub_self]
  have hh' := moved_increment (f := fun z => u (x+z)) hen hp hc hd hh
    (hm.comp (measurable_const.add measurable_id)) (fun z => hb (x+z))
    (fun z h' => by simpa [add_assoc] using hz z h')
  let F (z : X) := p z * inc u h (x+z)
  have hF : Integrable F := by simpa [F,inc,add_assoc] using hh'.1
  have hbound : |∫ z, F z| ≤ B*(L*‖h‖) := by simpa [F,inc,add_assoc] using hh'.2
  have hneg : Integrable (fun z => F (-z)) := hF.comp_neg
  have he : (fun z => p z * Viscosity.jump (inc u h) x z) = fun z => F z + F (-z) := by
    ext z
    rw [Viscosity.jump,h₀,mul_zero,sub_zero,mul_add]
    unfold F
    rw [(hen.kernels p hp).2.1 z]
  rw [linear,he,integral_add hF hneg,integral_neg_eq_self]
  linarith [abs_add_le (∫ z, F z) (∫ z, F z)]

#print axioms moved_linear

end NonLocalLib.Application.F4.Weak
