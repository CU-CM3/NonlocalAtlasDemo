module

public import NonLocalLib.Application.N11AffinePieces
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Uniform diagonal estimate for the two types of P1 hats

The patch volume and the slope or inball radius are local. The first
branch allows jumps of the zero extension. The second branch requires
Lipschitz continuity on the whole space, as for the zero-trace hats.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Set Filter
open scoped ENNReal
open NonLocalLib.Kernel.BondScale hiding energy

variable {d : ℕ} {u : Space d → ℝ} {h A L t : ℝ}

structure Hat (u : Space d → ℝ) (h A : ℝ) where
  radius : 0 < h
  size : 0 < A
  region : Set (Space d)
  measurable : Measurable u
  bound : ∀ x, |u x| ≤ 1
  zero : ∀ x, x ∉ region → u x = 0
  meas : MeasurableSet region
  finite : volume region ≠ ⊤
  support_size : volume.real region ≤ A*h^d

variable (H : Hat u h A)

def Hat.cover (H : Hat u h A) := H.region.indicator (fun _ => (1:ℝ))
theorem Hat.cover_nn (x) : 0 ≤ H.cover x :=
  indicator_nonneg (fun _ _ => zero_le_one) _
theorem Hat.cover_integrable : Integrable H.cover volume :=
  (integrableOn_const H.finite).integrable_indicator H.meas
theorem Hat.cover_mass : (∫ x, H.cover x) = volume.real H.region := by
  rw [cover,integral_indicator_const _ H.meas,smul_eq_mul,mul_one]

theorem Hat.dominated (x : Space d) : u x^2 ≤ H.cover x := by
  by_cases hx : x ∈ H.region
  · rw [cover,indicator_of_mem hx]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (H.bound x) 2
  simp [H.zero x hx,cover,indicator_of_notMem hx]

include H in
theorem Hat.square : Square u :=
  ⟨H.measurable,H.cover_integrable.mono_nonneg
    (H.measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall H.dominated)⟩

include H in
theorem Hat.mass_bound : mass u ≤ A * h^d :=
  (integral_mono H.square.finite H.cover_integrable H.dominated).trans
    (H.cover_mass.trans_le H.support_size)

def Slope (u : Space d → ℝ) (h L : ℝ) :=
  ∀ x z, |u (x+z) - u x| ≤ L*(‖z‖/h)

include H in
theorem Hat.shift_quadratic (hl : Slope u h L) (z : Space d) :
    shift univ u z ≤ (2*L^2*A) * h^d * (‖z‖/h)^2 := by
  let D := (L*(‖z‖/h))^2
  have hp : 0 ≤ D := sq_nonneg _
  have hi := H.cover_integrable
  have hi' := hi.comp_add_right z
  have hi₂ : Integrable (fun x => H.cover x + H.cover (x+z)) volume := hi.add hi'
  have b (x) : increment univ u z x ^ 2 ≤ D*(H.cover x + H.cover (x+z)) := by
    simp only [increment,mem_univ,and_self,↓reduceIte]
    by_cases hz : (x ∈ H.region ∨ x+z ∈ H.region)
    · have hc : 1 ≤ H.cover x + H.cover (x+z) := by
        rcases hz with hx|hx
        · exact (le_of_eq (indicator_of_mem hx (fun _ => (1:ℝ))).symm).trans (le_add_of_nonneg_right (H.cover_nn _))
        · rw [add_comm]
          exact (le_of_eq (indicator_of_mem hx (fun _ => (1:ℝ))).symm).trans (le_add_of_nonneg_right (H.cover_nn _))
      have hv := pow_le_pow_left₀ (abs_nonneg _) (hl x z) 2
      rw [sq_abs] at hv
      exact hv.trans (le_mul_of_one_le_right hp hc)
    · push Not at hz
      rw [H.zero _ hz.1,H.zero _ hz.2,sub_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hp (add_nonneg (H.cover_nn _) (H.cover_nn _))
  refine (integral_mono (H.square.integrable MeasurableSet.univ z) (hi₂.const_mul D) b).trans ?_
  rw [integral_const_mul,integral_add hi hi',integral_add_right_eq_self H.cover z,H.cover_mass]
  refine (mul_le_mul_of_nonneg_left (add_le_add H.support_size H.support_size) hp).trans_eq ?_
  unfold D
  ring

variable [NeZero d]

def localConstant (d : ℕ) (q : ℕ) (t A L : ℝ) :=
  (4 + 2*((d:ℝ)+2) + 2*L^2) * A * costShift d q t

include H in
theorem Hat.linear (ht : 0 < t) (h1 : t < 1) (s : Split u h) (L : ℝ) :
    Integrable (loss t u) (volume.prod volume) ∧
    energy t u ≤ localConstant d 1 t A L * h^((d:ℝ)-t) := by
  have hh := H.radius
  have ha := H.size
  refine shift_energy (q:=1) ⟨ht,Or.inl ⟨rfl,h1⟩⟩ hh H.square ?_ ?_
  · refine (mul_le_mul_of_nonneg_left H.mass_bound (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc 4]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg L,show (0:ℝ)≤d by positivity]) ha.le)
      (by positivity)
  intro z hz
  rw [pow_one]
  refine (s.shift_linear H.square hh z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left H.mass_bound (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg L]) ha.le) (by positivity)

include H in
theorem Hat.quadratic (ht : 0 < t) (h2 : t < 2) (hl : Slope u h L) :
    Integrable (loss t u) (volume.prod volume) ∧
    energy t u ≤ localConstant d 2 t A L * h^((d:ℝ)-t) := by
  have hh := H.radius
  have ha := H.size
  refine shift_energy (q:=2) ⟨ht,Or.inr ⟨rfl,h2⟩⟩ hh H.square ?_ ?_
  · refine (mul_le_mul_of_nonneg_left H.mass_bound (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc 4]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg L,show (0:ℝ)≤d by positivity]) ha.le)
      (by positivity)
  intro z _
  refine (H.shift_quadratic hl z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [show (0:ℝ)≤d by positivity]) ha.le) (by positivity)

#print axioms Hat.linear
#print axioms Hat.quadratic
end NonLocalLib.Application.N11.Critical
