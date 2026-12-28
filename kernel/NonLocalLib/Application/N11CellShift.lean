module

public import NonLocalLib.Application.N11ShiftBridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · A linear translation bound for one cut-off nodal coordinate

Contract a convex cell towards an inball. Two translates then both
dominate the same multiple of the starting value. This controls their
correlation even when the zero extension jumps at cell faces.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Set Filter Metric
open NonLocalLib.Kernel.BondScale hiding energy

variable {d : ℕ} {u : Space d → ℝ} {r h : ℝ}

def product (u : Space d → ℝ) (z x : Space d) := u x * u (x+z)
def correlate (u : Space d → ℝ) (z : Space d) := ∫ x, product u z x

theorem prod_int (hu : Square u) (z : Space d) : Integrable (product u z) volume := by
  have hm : Measurable (product u z) :=
    hu.measurable.mul (hu.measurable.comp (measurable_id.add_const z))
  refine (hu.finite.add (hu.finite.comp_add_right z)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖u x * u (x+z)‖ ≤ u x ^ 2 + u (x+z) ^ 2
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [sq_nonneg (u x + u (x+z)),sq_nonneg (u x - u (x+z)),
    sq_nonneg (u x),sq_nonneg (u (x+z))]

theorem shift_correlation (hu : Square u) (z : Space d) :
    shift univ u z = 2 * (mass u - correlate u z) := by
  have he (x) : increment univ u z x ^ 2 =
      u x^2 + u (x+z)^2 - 2 * product u z x := by
    simp only [increment,mem_univ,and_self,↓reduceIte,product]
    ring
  have hi := hu.finite.comp_add_right z
  simp_rw [shift,he]
  have hsum : Integrable (fun x => u x ^ 2 + u (x + z)^2) volume := hu.finite.add hi
  rw [integral_sub hsum ((prod_int hu z).const_mul 2),
    integral_add hu.finite hi,integral_add_right_eq_self (fun x => u x^2) z,integral_const_mul]
  unfold mass correlate
  ring

/-- A nonnegative field, extended by zero, on one cell. The last
field is concavity along segments towards points of an inscribed ball. -/
structure Piece (u : Space d → ℝ) (c : Space d) (h : ℝ) : Prop where
  square : Square u
  nonneg : ∀ x, 0 ≤ u x
  toward : ∀ x y, dist y c ≤ h → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    (1-r) * u x ≤ u ((1-r) • x + r • y)

variable {c : Space d}

theorem piece_of_affine (hu : Square u) (hn : ∀ x, 0 ≤ u x)
    (S : Set (Space d)) (hb : closedBall c h ⊆ S)
    (hs : ∀ x, x ∉ S → u x = 0)
    (ha : ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      u ((1-r) • x + r • y) = (1-r)*u x + r*u y) :
    Piece u c h := by
  refine ⟨hu,hn,?_⟩
  intro x y hy r hr h1
  by_cases hx : x ∈ S
  · have hy' := hb (mem_closedBall.mpr hy)
    rw [ha x hx y hy' r hr h1]
    exact le_add_of_nonneg_right (mul_nonneg hr (hn y))
  rw [hs x hx,mul_zero]
  exact hn _

theorem Piece.correlation (hu : Piece u c h) (z : Space d)
    (hr : 0 < r) (hr1 : r < 1) (hz : ‖z‖ ≤ r*h) :
    (1-r)^(d+2) * mass u ≤ correlate u z := by
  let w := c + r⁻¹ • z
  let a := 1-r
  have ha : 0 < a := sub_pos.mpr hr1
  have hw : dist w c ≤ h := by
    unfold w
    rw [dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr]
    exact hz
  have hh : 0 ≤ h := le_trans dist_nonneg hw
  have he (x : Space d) : a^2 * (u x)^2 ≤ product u z (a • x + r • c) := by
    have h₁ := hu.toward x c (by simpa using hh) r hr.le hr1.le
    have h₂ := hu.toward x w hw r hr.le hr1.le
    have eq : r • w = r • c + z := by
      rw [show w = c + r⁻¹ • z from rfl,smul_add,smul_inv_smul₀ hr.ne']
    rw [eq,← add_assoc] at h₂
    rw [product,← mul_pow,pow_two]
    exact mul_le_mul h₁ h₂ (mul_nonneg ha.le (hu.nonneg x)) (hu.nonneg _)
  let f := fun x => product u z (x + r • c)
  have fi : Integrable f volume := (prod_int hu.square z).comp_add_right _
  have h₁ := integral_mono (hu.square.finite.const_mul (a^2))
    (fi.comp_smul ha.ne') he
  change (∫ x, a^2 * (u x)^2) ≤ ∫ x, f (a • x) at h₁
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume f a (hR:=ha.le),
    finrank_euclideanSpace_fin,smul_eq_mul,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h₁
  unfold f at h₁
  rw [integral_add_right_eq_self (product u z) (r • c)] at h₁
  change a^(d+2)*(∫ x, u x^2) ≤ ∫ x, product u z x
  rw [pow_add]
  exact (by ring : a^d*a^2*(∫ x, u x^2) = a^2*(∫ x, u x^2)*a^d).trans_le h₁

#print axioms shift_correlation
#print axioms piece_of_affine
#print axioms Piece.correlation

end NonLocalLib.Application.N11.Critical
