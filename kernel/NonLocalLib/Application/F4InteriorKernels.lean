module

public import NonLocalLib.Application.F4InteriorOscillate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the L¹ kernel perturbation of Section 14

The full kernel is nonnegative. The perturbation may have either sign.
Its norm is the integral of its absolute value, with no smallness
condition.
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


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {κ : ℝ} {k W : Space n → ℝ} {K : Set (Space n → ℝ)}

structure Split (a b σ κ : ℝ) (k : X → ℝ) : Prop where
  meas : Measurable k
  nonneg : ∀ᵐ z ∂vol, 0 ≤ k z
  parts : ∃ w : X → ℝ, Integrable w ∧ (∫ z, |w z|) ≤ κ ∧
    ∀ᵐ z ∂vol, (2-σ)*a*weight σ z ≤ k z-w z ∧ k z-w z ≤ (2-σ)*b*weight σ z

structure Perturbed (a b σ κ : ℝ) (K : Set (X → ℝ)) : Prop where
  nonempty : K.Nonempty
  members : ∀ k ∈ K, Split a b σ κ k

theorem jump_control (h : ∀ w, |u w| ≤ B) (x z : X) :
    |Viscosity.jump u x z| ≤ 4*B := by
  rw [Viscosity.jump,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h (x+z))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h (x+ -z))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (h x)
  constructor <;> linarith

theorem Split.integrable [NeZero n] (hk : Split a b σ κ k)
    (hs : 0 < σ) (hσ : σ < 2) (_hb : 0 < b)
    (hu : Datum u) (h : QuadAt u x) :
    Integrable (fun z => k z * Viscosity.jump u x z) := by
  obtain ⟨w,hw,_,hkw⟩ := hk.parts
  obtain ⟨D,hD,hd⟩ := hu.finite
  have hi := (weight_envelope hs hσ).integrable_jump hu h
  have hj := (hi.const_mul ((2-σ)*b)).fun_add (hw.abs.const_mul (4*D))
  refine hj.mono' (hk.meas.mul (jump_meas hu x)).aestronglyMeasurable ?_
  filter_upwards [hk.nonneg,hkw] with z hz hz'
  have hh : k z ≤ (2-σ)*b*weight σ z + |w z| := by
    linarith [le_abs_self (w z),hz'.2]
  rw [norm_mul,Real.norm_of_nonneg hz,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (Viscosity.jump u x z)),
    mul_le_mul_of_nonneg_right (jump_control hd x z) (abs_nonneg (w z))]

theorem linear_upper {a b p d A : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    (h : p*a ≤ A ∧ A ≤ p*b) :
    A*d ≤ p * mix b a d := by
  rw [mix_max hab]
  rcases le_total 0 d with h'|h'
  · exact (mul_le_mul_of_nonneg_right h.2 h').trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
  exact (mul_le_mul_of_nonpos_right h.1 h').trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hp)

theorem Split.linear_le [NeZero n] (hk : Split a b σ κ k)
    (hs : 0 < σ) (hσ : σ < 2) (ha : 0 < a) (hab : a ≤ b)
    (hu : Datum u) (h : ContDiffAt ℝ 2 u x) (hbnd : ∀ w, |u w| ≤ B) :
    linear k u x ≤ extremal b a σ u x + 4*B*κ := by
  have hi := hk.integrable hs hσ (ha.trans_le hab) hu (quad_of_smooth h)
  have hj := integrable_lower hs hσ hu h b a
  obtain ⟨w,hw,hκ,hkw⟩ := hk.parts
  have hB := (abs_nonneg _).trans (hbnd x)
  have hmono : (fun z => k z * Viscosity.jump u x z) ≤ᵐ[vol]
      fun z => (2-σ) * integrand b a σ u x z + 4*B*|w z| := by
    filter_upwards [hkw] with z hz
    have hp := linear_upper (d := Viscosity.jump u x z) hab
      (mul_nonneg (sub_nonneg.mpr hσ.le) (weight_nonneg σ z))
      (show (2-σ)*weight σ z*a ≤ k z-w z ∧ k z-w z ≤ (2-σ)*weight σ z*b by
        rw [mul_right_comm _ _ a,mul_right_comm _ _ b]
        exact hz)
    have hh := (le_abs_self (w z * Viscosity.jump u x z)).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (jump_control hbnd x z)
        (abs_nonneg _)))
    rw [integrand,show delta u x z = Viscosity.jump u x z by rw [delta_eq,Viscosity.jump,
      sub_eq_add_neg x z]]
    linarith
  have hm := integral_mono_ae hi ((hj.const_mul (2-σ)).fun_add (hw.abs.const_mul (4*B))) hmono
  rw [integral_add (hj.const_mul (2-σ)) (hw.abs.const_mul (4*B)),
    integral_const_mul,integral_const_mul] at hm
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hκ (by positivity)))

theorem Perturbed.plus_le [NeZero n] (hk : Perturbed a b σ κ K)
    (hs : 0 < σ) (hσ : σ < 2) (ha : 0 < a) (hab : a ≤ b)
    (hu : Datum u) (h : ContDiffAt ℝ 2 u x) (hbnd : ∀ w, |u w| ≤ B) :
    plus K u x ≤ extremal b a σ u x + 4*B*κ := by
  apply csSup_le (hk.nonempty.image _)
  rintro _ ⟨k,hk',rfl⟩
  exact (hk.members k hk').linear_le hs hσ ha hab hu h hbnd

#print axioms Perturbed.plus_le

end NonLocalLib.Application.F4.Weak
