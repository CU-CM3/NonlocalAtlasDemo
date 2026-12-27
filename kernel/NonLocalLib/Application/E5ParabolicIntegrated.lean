module

public import NonLocalLib.Application.E5ParabolicComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated coercive term with a signed exterior remainder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable (hw : Touch μ c K R z d φ ψ u)

theorem reward_int (hu : Limited μ u) (hr : 0 < R) :
    Integrable (reward z R d u) μ ∧
      (∫ y, reward z R d u y ∂μ) =
        ((∫ y in ball z R, u y ∂μ) - d*(R^dim*vol μ))*floorK E R -
          spread E * burden μ z R u := by
  let : IsFiniteMeasure (μ.restrict (ball z R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := hu.on_ball z R
  have h₁ := (integrable_indicator_iff (μ:=μ) (f:=fun y => (u y-d)*floorK E R)
    (measurableSet_ball (x:=z) (ε:=R))).mpr ((hi.sub (integrable_const d)).mul_const _)
  have h₂ := (debit_int hr hu (z:=z)).const_mul (spread E)
  refine ⟨h₁.sub h₂,?_⟩
  unfold reward burden
  rw [integral_sub h₁ h₂,integral_indicator measurableSet_ball,
    integral_mul_const,integral_sub hi (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_comm _ d,volume_ball μ hr,integral_const_mul]

namespace Touch
include hw

theorem energy_lower (hc : 0 < c) (hu : Limited μ u) (hG : Lift bond (defect d φ u) G)
    (hT : Lift bond (probe d φ ψ u) T) (hi : Integrable (probe d φ ψ u) μ) :
    2*c * (∫ y, reward z R d u y ∂μ) * (∫ x, probe d φ ψ u x ∂μ) ≤ ⟪G,T⟫ := by
  have hr := (reward_int (z:=z) (d:=d) hu hw.radius).1
  obtain ⟨hF,he⟩ := pairing hc hG hT
  have hm : (∫ a, c*(probe d φ ψ u a.1 * reward z R d u a.2 +
        reward z R d u a.1 * probe d φ ψ u a.2) ∂μ.prod μ) ≤
      ∫ a, formC (defect d φ u) (probe d φ ψ u) 1 c a ∂μ.prod μ := by
    apply integral_mono_ae (((hi.mul_prod hr).add (hr.mul_prod hi)).const_mul _) hF
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw.sign,
      Measure.quasiMeasurePreserving_snd.ae hw.sign] with a ha hb
    have h := hw.compare_pair ha hb
    rw [mul_comm (probe d φ ψ u a.2)] at h
    exact mul_le_mul_of_nonneg_left h hc.le
  rw [he]
  rw [integral_const_mul,integral_add (hi.mul_prod hr) (hr.mul_prod hi),
    integral_prod_mul,integral_prod_mul] at hm
  linarith only [hm]

theorem energy_upper (hc : 0 < c) (hP : Lift bond φ P)
    (hT : Lift bond (probe d φ ψ u) T) (hi : Integrable (probe d φ ψ u) μ) :
    ⟪P,T⟫ ≤ 4*K/R * (∫ x, probe d φ ψ u x ∂μ) := by
  have hv : Limited μ (probe d φ ψ u) := ⟨hT.meas,1,Eventually.of_forall fun x => by
    rw [abs_of_nonneg (hw.size x).1]
    exact (hw.size x).2⟩
  rw [real_inner_comm,fractional_pair hc hv hT hw.inner hP,← integral_const_mul]
  apply integral_mono (hv.multiply (response_int hw.inner)) (hi.const_mul _)
  intro x
  change probe d φ ψ u x * response μ c φ x ≤ 4*K/R * probe d φ ψ u x
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (response_cap hw.inner _)) (hw.size _).1

end Touch

end NonLocalLib.Application.E5Parabolic
