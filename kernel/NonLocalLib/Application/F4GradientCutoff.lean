module

public import NonLocalLib.Application.F4GradientDoubling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, cutoff and bounded local increments

The ramp is one on the inner ball and vanishes before the available
modulus ends. Its Lipschitz bound controls increments crossing the edge.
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

def gate (R d : ℝ) (z : X) := max (min ((R-d-‖z‖)/d) 1) 0

def innerPart (u : X → ℝ) (R d : ℝ) (z : X) := gate R d z * u z
def outerPart (u : X → ℝ) (R d : ℝ) (z : X) := u z - innerPart u R d z

theorem gate_range (R d : ℝ) (z : X) : gate R d z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

theorem gate_edge (hd : 0 < d) (hz : R ≤ ‖z‖) : gate R d z = 0 := by
  exact max_eq_right ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hd.le))

theorem gate_one (hd : 0 < d) (hz : ‖z‖ ≤ R-2*d) : gate R d z = 1 := by
  unfold gate
  rw [min_eq_right ((one_le_div hd).mpr (by linarith)),max_eq_left zero_le_one]

theorem gate_continuous (R d : ℝ) : Continuous (gate R d : X → ℝ) := by
  unfold gate
  fun_prop

theorem gate_diff (hd : 0 < d) (R : ℝ) (x y : X) :
    |gate R d x-gate R d y| ≤ dist x y/d := by
  have hclip (p q : ℝ) : |max (min p 1) 0 - max (min q 1) 0| ≤ |p-q| := by
    have hlow := neg_le_abs (p-q)
    have hhi := le_abs_self (p-q)
    have hp := abs_nonneg (p-q)
    rw [abs_le]
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith
  refine (hclip _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hd,sub_sub_sub_cancel_left]
  exact div_le_div_of_nonneg_right (by
    rw [abs_sub_comm,dist_eq_norm]
    exact abs_norm_sub_norm_le _ _) hd.le

theorem outer_zero (hd : 0 < d) (hz : ‖z‖ ≤ R-2*d) (u : X → ℝ) :
    outerPart u R d z = 0 := by simp [outerPart,innerPart,gate_one hd hz]

theorem outer_bound (hb : ∀ z, |u z| ≤ B) (R d : ℝ) (z : X) :
    |outerPart u R d z| ≤ B := by
  have hg := gate_range R d z
  rw [outerPart,innerPart,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hg.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hg.1)).trans (hb z)

theorem outer_meas (hu : Measurable u) (R d : ℝ) : Measurable (outerPart u R d) :=
  hu.sub ((gate_continuous _ _).measurable.mul hu)

theorem small_power (hβ : β ≤ 1) (hh : ‖h‖ ≤ 1) : ‖h‖ ≤ ‖h‖^β := by
  rcases (norm_nonneg h).eq_or_lt with he|he
  · exact he.ge.trans (Real.rpow_nonneg (norm_nonneg _) _)
  exact (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge he hh hβ)

theorem cutoff_increments (hu : Modulus u (ball (0:X) R) β (M*B))
    (hb : ∀ z, |u z| ≤ B) (hM : 0 < M) (hd : 0 < d) (hh : ‖h‖ ≤ 1) (hβ : β ≤ 1) (x : X) :
    |inc (innerPart u R d) h x| ≤ (M+d⁻¹)*B*‖h‖^β := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hg := gate_range R d x
  have h₁ : |gate R d x*(u (x+h)-u x)| ≤ M*B*‖h‖^β := by
    by_cases hx : ‖x‖ < R
    · have h' := hu x (by simpa using hx) (x+h)
      rw [abs_sub_comm,dist_comm,dist_eq_norm,add_sub_cancel_left] at h'
      rw [abs_mul,abs_of_nonneg hg.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hg.2).trans h'
    rw [gate_edge hd (le_of_not_gt hx),zero_mul,abs_zero]
    positivity
  have h₂ : |(gate R d (x+h)-gate R d x)*u (x+h)| ≤ ‖h‖^β/d*B := by
    rw [abs_mul]
    have hh' := gate_diff hd R (x+h) x
    rw [dist_eq_norm,add_sub_cancel_left] at hh'
    exact mul_le_mul (hh'.trans (div_le_div_of_nonneg_right (small_power hβ hh) hd.le))
      (hb _) (abs_nonneg _) (by positivity)
  have he : inc (innerPart u R d) h x =
      gate R d x*(u (x+h)-u x) + (gate R d (x+h)-gate R d x)*u (x+h) := by
    unfold inc innerPart
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

#print axioms cutoff_increments

end NonLocalLib.Application.F4.Weak
