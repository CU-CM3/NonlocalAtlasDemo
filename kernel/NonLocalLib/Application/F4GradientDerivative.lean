module

public import NonLocalLib.Application.F4GradientDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a quantitative Fréchet derivative

Continuity of the limiting additive map follows from continuity of the
original function at the base point and the proved remainder estimate.
The estimate also controls the full operator norm of the derivative and
the Hölder seminorm of its variation.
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

theorem vanish_power (hα : 0 < α) (A : ℝ) :
    Tendsto (fun h : X => A * ‖h‖^α) (𝓝 0) (𝓝 0) := by
  have hh : Tendsto (fun h : X => ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm (E := X)).tendsto 0
  simpa [Real.zero_rpow hα.ne'] using
    (hh.rpow_const (Or.inr hα.le)).const_mul A

theorem additive_limit_continuous (h : ContinuousAt u x) (hα : 0 < α)
    (f : X →+ ℝ) (he : ∀ z, |inc u z x - f z| ≤ A * ‖z‖^(1+α)) :
    Continuous (f : X → ℝ) := by
  apply continuous_of_continuousAt_zero
  have h₁ : Tendsto (fun z : X => inc u z x) (𝓝 0) (𝓝 0) := by
    have h' : Tendsto (fun z : X => x+z) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using (show Continuous (fun z : X => x+z) by fun_prop).tendsto 0
    simpa [inc,Function.comp_def] using (h.tendsto.comp h').sub_const (u x)
  have h₂ : Tendsto (fun z : X => inc u z x - f z) (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm (fun z => by rw [Real.norm_eq_abs]; exact he z)
      (vanish_power (by positivity : 0 < 1+α) A)
  simpa [ContinuousAt] using h₁.sub h₂

theorem mixed_derivative (hM : Mixed u Ω α A) (hx : x ∈ Ω) (hc : ContinuousAt u x)
    (hA : 0 ≤ A) (hα : 0 < α) :
    HasFDerivAt u (fderiv ℝ u x) x ∧
    ∀ z, |inc u z x - fderiv ℝ u x z| ≤ A/(1-slopeRatio α) * ‖z‖^(1+α) := by
  obtain ⟨f,hf⟩ := slopes_exist hM hx hA hα
  have h₀ : f 0 = 0 := by simpa using slopes_additive hM hx hα hf 0 0
  let g : X →+ ℝ := ⟨⟨f,h₀⟩,slopes_additive hM hx hα hf⟩
  have hr := slope_remainder hM hx hA hα hf
  have hg := additive_limit_continuous hc hα g hr
  let L := g.toRealLinearMap hg
  have he (z : X) : |inc u z x - L z| ≤ A/(1-slopeRatio α) * ‖z‖^(1+α) := hr z
  have hd : HasFDerivAt u L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [(vanish_power (n := n) hα (A/(1-slopeRatio α))).eventually
      (gt_mem_nhds hε)] with z hz
    rw [Real.norm_eq_abs]
    refine (he z).trans ?_
    rw [Real.rpow_add' (norm_nonneg z) (by positivity : (1:ℝ)+α ≠ 0),Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hz) (norm_nonneg z)]
  rw [hd.fderiv]
  exact ⟨hd,he⟩

#print axioms mixed_derivative

def remBound (α A : ℝ) := A/(1-slopeRatio α)

theorem remBound_nonneg (hα : 0 < α) (hA : 0 ≤ A) : 0 ≤ remBound α A :=
  div_nonneg hA (sub_nonneg.mpr (ratio_small hα).le)

theorem mixed_derivative_bound (hM : Mixed u Ω α A) (hx : x ∈ Ω) (hc : ContinuousAt u x)
    (hA : 0 ≤ A) (hα : 0 < α) (hb : ∀ z, |u z| ≤ B) :
    ‖fderiv ℝ u x‖ ≤ 2*B+remBound α A := by
  have hr := remBound_nonneg hα hA
  have hB := (abs_nonneg _).trans (hb x)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro z hz
  have h := (mixed_derivative hM hx hc hA hα).2 z
  rw [hz,Real.one_rpow,mul_one,abs_sub_comm] at h
  have hh : |inc u z x| ≤ 2*B :=
    (abs_sub _ _).trans (by linarith [hb (x+z),hb x])
  rw [Real.norm_eq_abs]
  unfold remBound
  linarith [abs_sub_abs_le_abs_sub (fderiv ℝ u x z) (inc u z x)]

theorem mixed_derivative_holder (hM : Mixed u Ω α A)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hc : ∀ z ∈ Ω, ContinuousAt u z)
    (hA : 0 ≤ A) (hα : 0 < α) :
    ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ (2*remBound α A+A)*dist x y^α := by
  have hr := remBound_nonneg hα hA
  have hpos : 0 ≤ (2*remBound α A+A)*dist x y^α := by positivity
  by_cases hxy : x = y
  · simpa [hxy] using hpos
  let r := dist x y
  have hr' : 0 < r := dist_pos.mpr hxy
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hpos ?_
  intro z hz
  let w := r • z
  have hw : ‖w‖ = r := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg hr'.le,hz,mul_one]
  have h₁ := (mixed_derivative hM hx (hc x hx) hA hα).2 w
  have h₂ := (mixed_derivative hM hy (hc y hy) hA hα).2 w
  have h₃ := hM x hx (y-x) w
  have hdist : ‖y-x‖ = r := by rw [← dist_eq_norm,dist_comm]
  rw [add_sub_cancel,hdist,hw,max_self] at h₃
  rw [show w = r • z from rfl] at h₃
  rw [hw,show w = r • z from rfl,map_smul,smul_eq_mul] at h₁ h₂
  change ‖fderiv ℝ u x z - fderiv ℝ u y z‖ ≤ _
  rw [Real.norm_eq_abs]
  apply (mul_le_mul_iff_right₀ hr').mp
  change r * _ ≤ r * ((2*remBound α A+A)*r^α)
  have he : r*(2*remBound α A+A)*r^α = (2*remBound α A+A)*r^(1+α) := by
    rw [Real.rpow_add hr',Real.rpow_one]
    ring
  rw [← mul_assoc,he,show r * |fderiv ℝ u x z - fderiv ℝ u y z| =
    |r * (fderiv ℝ u x z - fderiv ℝ u y z)| by rw [abs_mul,abs_of_pos hr'],abs_le]
  unfold remBound
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

#print axioms mixed_derivative_holder

/-- An explicit C¹,α bound. The three constants control the supremum,
the operator norm of the Fréchet derivative, and its Hölder seminorm. -/
def GradientBound (α S : ℝ) (u : X → ℝ) (Ω : Set X) :=
  ∃ B D E : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ E ∧ B+D+E ≤ S ∧
    (∀ x ∈ Ω, |u x| ≤ B ∧ HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ D) ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ E * dist x y^α

theorem mixed_gradient (hM : Mixed u Ω α (M*B)) (hc : ∀ z ∈ Ω, ContinuousAt u z)
    (hm : 0 < M) (hα : 0 < α) (hb : ∀ z, |u z| ≤ B) :
    GradientBound α ((3 + 3*remBound α M + M)*B) u Ω := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hA := mul_nonneg hm.le hB
  have hr := remBound_nonneg hα hA
  refine ⟨B,2*B+remBound α (M*B),2*remBound α (M*B)+M*B,
    hB,by positivity,by positivity,?_,?_,?_⟩
  · exact le_of_eq (by unfold remBound; ring)
  · intro x hx
    exact ⟨hb x,(mixed_derivative hM hx (hc _ hx) hA hα).1,
      mixed_derivative_bound hM hx (hc _ hx) hA hα hb⟩
  exact fun _ hx _ hy => mixed_derivative_holder hM hx hy hc hA hα

#print axioms mixed_gradient

end NonLocalLib.Application.F4.Weak
