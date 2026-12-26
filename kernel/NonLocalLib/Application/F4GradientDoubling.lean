module

public import NonLocalLib.Application.F4GradientDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the telescoping improvement of an interior modulus

A mixed increment bound gives a stronger modulus before the exponent
reaches one. A hypothetical violating displacement doubles to another
violation, eventually contradicting the original uniform bound.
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

def Modulus (u : X → ℝ) (Ω : Set X) (β A : ℝ) :=
  ∀ x ∈ Ω, ∀ y, |u x-u y| ≤ A * dist x y^β

def PairBound (u : X → ℝ) (Ω : Set X) (α β d A : ℝ) :=
  ∀ x ∈ Ω, ∀ h k : X, ‖h‖ < d/2 → ‖k‖ < d/2 →
    |inc u k (x+h) - inc u k x| ≤ A * ‖k‖^β * ‖h‖^α

def PairPower (u : X → ℝ) (Ω : Set X) (γ A : ℝ) :=
  ∀ x ∈ Ω, ∀ h k : X, |inc u k (x+h) - inc u k x| ≤ A * (max ‖h‖ ‖k‖)^γ

theorem inc_le (hb : ∀ z, |u z| ≤ B) (x h : X) : |inc u h x| ≤ 2*B :=
  (abs_sub _ _).trans (by linarith [hb (x+h),hb x])

theorem pair_power (h : PairBound u Ω α β d (M*B)) (hb : ∀ z, |u z| ≤ B)
    (hM : 0 < M) (hd : 0 < d) (hα : 0 < α) (hβ : 0 ≤ β) :
    PairPower u Ω (α+β) ((M+4/(d/2)^(α+β))*B) := by
  have hB := (abs_nonneg _).trans (hb 0)
  intro x hx w z
  let t := max ‖w‖ ‖z‖
  have hw : ‖w‖ ≤ t := le_max_left _ _
  have hz : ‖z‖ ≤ t := le_max_right _ _
  have ht : 0 ≤ t := (norm_nonneg _).trans hw
  change _ ≤ _ * t^(α+β)
  rcases lt_or_ge t (d/2) with hsmall|hbig
  · refine (h x hx w z (hw.trans_lt hsmall) (hz.trans_lt hsmall)).trans ?_
    rw [Real.rpow_add' ht (by positivity : α+β ≠ 0),mul_assoc (M*B),mul_comm (‖z‖^β)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB)
      (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hw hα.le)
        (Real.rpow_le_rpow (norm_nonneg _) hz hβ) (by positivity) (by positivity))
      (by positivity) (by positivity)
  · have he := Real.rpow_le_rpow (show 0 ≤ d/2 by positivity) hbig
      (add_nonneg hα.le hβ)
    have hlarge := mul_le_mul_of_nonneg_left he
      (show 0 ≤ (M+4/(d/2)^(α+β))*B by positivity)
    have hpow : 0 < (d/2)^(α+β) := by positivity
    have hc : (4/(d/2)^(α+β))*B*(d/2)^(α+β) = 4*B := by field_simp
    exact (abs_sub _ _).trans (by
      linarith [inc_le hb (x+w) z,inc_le hb x z,
        show 0 ≤ M*B*(d/2)^(α+β) by positivity])

variable {γ : ℝ}

def stepCost (M γ : ℝ) := 2 + M/(2-2^γ)

theorem double_pos (hg : γ < 1) : (0:ℝ) < 2-2^γ := sub_pos.mpr
  ((Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hg).trans_eq
    (Real.rpow_one _))

theorem stepCost_ge (hM : 0 < M) (hg : γ < 1) : 2 ≤ stepCost M γ :=
  le_add_of_nonneg_right (div_nonneg hM.le (double_pos hg).le)

theorem cost_absorb (M : ℝ) (hg : γ < 1) :
    stepCost M γ*2^γ + M ≤ 2*stepCost M γ := by
  have h := double_pos hg
  have h' : M/(2-2^γ)*(2-2^γ) = M := div_mul_cancel₀ _ h.ne'
  unfold stepCost
  linarith

theorem doubling (h : PairPower u Ω α (M*B)) (hb : ∀ z, |u z| ≤ B)
    (hx : x ∈ Ω) (hM : 0 < M) (hg : γ ∈ Ico 0 1) (hle : γ ≤ α) (w : X)
    (hbad : stepCost M γ*B*‖w‖^γ < |inc u w x|) :
    stepCost M γ*B*‖(2:ℝ) • w‖^γ < |inc u ((2:ℝ) • w) x| := by
  have hB := (abs_nonneg _).trans (hb x)
  have hw : ‖w‖ < 1 := by
    by_contra! hw
    have hh := mul_le_mul_of_nonneg_right (stepCost_ge hM hg.2) hB
    linarith [(hh.trans (le_mul_of_one_le_right
      (mul_nonneg (by linarith [stepCost_ge hM hg.2]) hB) (Real.one_le_rpow hw hg.1))),inc_le hb x w]
  have hpos : 0 < ‖w‖ := by
    by_contra! h'
    have hz := norm_le_zero_iff.mp h'
    rw [hz,inc,add_zero,sub_self,abs_zero] at hbad
    have hp := stepCost_ge hM hg.2
    exact (not_lt.mpr (by positivity)) hbad
  have hh := h x hx w w
  rw [max_self] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hpos hw.le hle) (by positivity))
  have hid : 2*inc u w x = inc u ((2:ℝ) • w) x - (inc u w (x+w) - inc u w x) := by
    rw [two_smul]
    unfold inc
    rw [add_assoc]
    ring
  have ht := abs_sub (inc u ((2:ℝ) • w) x) (inc u w (x+w) - inc u w x)
  rw [← hid,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos.le]
  linarith [mul_le_mul_of_nonneg_right (cost_absorb M hg.2)
    (show 0 ≤ B*‖w‖^γ by positivity)]

theorem pair_modulus (h : PairPower u Ω α (M*B)) (hb : ∀ z, |u z| ≤ B)
    (hM : 0 < M) (hg : γ ∈ Ico 0 1) (hle : γ ≤ α) :
    Modulus u Ω γ (stepCost M γ*B) := by
  intro x hx y
  have hB := (abs_nonneg _).trans (hb x)
  have hc : 0 < stepCost M γ := by linarith [stepCost_ge hM hg.2]
  rw [abs_sub_comm,dist_comm,dist_eq_norm]
  by_contra! hbad
  have hv : 0 < ‖y-x‖ := by
    by_contra! hh
    have hy := sub_eq_zero.mp (norm_le_zero_iff.mp hh)
    rw [hy,sub_self,sub_self,abs_zero] at hbad
    exact (not_lt.mpr (by positivity)) hbad
  have hh (k : ℕ) :
      stepCost M γ*B*‖((2:ℝ)^k) • (y-x)‖^γ < |inc u (((2:ℝ)^k) • (y-x)) x| := by
    induction k with
    | zero => simpa [inc] using hbad
    | succ k ih =>
      rw [pow_succ',mul_smul]
      exact doubling h hb hx hM hg hle _ ih
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/‖y-x‖) (by norm_num : (1:ℝ) < 2)
  have hlarge : 1 ≤ ‖((2:ℝ)^k) • (y-x)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact ((div_lt_iff₀ hv).mp hk).le
  have hbase := mul_le_mul_of_nonneg_right (stepCost_ge hM hg.2) hB
  exact (not_lt.mpr ((inc_le hb x _).trans (hbase.trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlarge hg.1))))) (hh k)

#print axioms pair_modulus

end NonLocalLib.Application.F4.Weak
