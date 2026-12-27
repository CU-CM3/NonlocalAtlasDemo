module

public import NonLocalLib.Application.E5ParabolicIntegrated
public import NonLocalLib.Application.E5ParabolicConversions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing the comparison defect to vanish on a time step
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
namespace Touch
include hw

theorem advance (hh : 0 < h) (hc : 0 < c) (hu : Limited μ u)
    (hm : March μ c h W₀ W₁ u) (h₀ : Limited μ W₀) (h₁ : Limited μ W₁)
    (ht : ∀ᵐ x ∂μ, x ∈ ball z (R/2) → 0 < defect d φ u x → W₁ x - W₀ x ≤ h*L)
    (hs : d*(4*K/R)+L < 2*c*(∫ x, reward z R d u x ∂μ)) :
    ∀ᵐ x ∂μ, x ∈ ball z R → d*φ x ≤ u x := by
  obtain ⟨G,hG,eq⟩ := hm
  obtain ⟨P,hP⟩ := E6EulerCore.smooth (μ:=μ) (by norm_num : (1:ℝ) ∈ Ioo (0:ℝ) 2)
    hc hw.inner.compact hw.inner.smooth
  obtain ⟨T,hT,hi⟩ := hw.test hc hG
  have hlow := hw.energy_lower hc hu (difference_lift hG hP d) hT.toLift hi
  rw [inner_sub_left,real_inner_smul_left] at hlow
  have hupp := hw.energy_upper hc hP hT.toLift hi
  have he : -h*⟪G,T⟫ ≤ h*L * (∫ x, probe d φ ψ u x ∂μ) := by
    rw [← eq _ _ hT hi,E5Tests.dual,← integral_const_mul]
    simp only [Pi.sub_apply,sub_mul]
    apply integral_mono_ae ((h₁.multiply hi).sub (h₀.multiply hi)) (hi.const_mul _)
    filter_upwards [hw.sign,ht] with x hx ht'
    change W₁ x * _ - W₀ x * _ ≤ _
    rw [← sub_mul]
    rcases (hw.size x).1.eq_or_lt with hz|hp
    · rw [← hz,mul_zero,mul_zero]
    obtain ⟨hx',hp',_⟩ := hw.support hx hp
    exact mul_le_mul_of_nonneg_right (ht' hx' hp') hp.le
  have hn : 0 ≤ᵐ[μ] probe d φ ψ u := Eventually.of_forall fun x => (hw.size x).1
  have hh₀ : (∫ x, probe d φ ψ u x ∂μ) = 0 := by
    refine le_antisymm (not_lt.mp fun hp => ?_) (integral_nonneg_of_ae hn)
    linarith only [mul_le_mul_of_nonneg_left hlow hh.le,
      mul_le_mul_of_nonneg_left hupp (mul_nonneg hh.le hw.height),he,
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hs hp) hh]
  filter_upwards [hw.sign,(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hh₀] with x hx hz
  intro hx'
  exact not_lt.mp fun hf => (hw.contact (sub_pos.mpr hf) (hx hx')).ne' hz

end Touch

end NonLocalLib.Application.E5Parabolic
