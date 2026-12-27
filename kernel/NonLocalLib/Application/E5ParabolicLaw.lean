module

public import NonLocalLib.Application.E5ParabolicFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented implicit equations and testing with a smooth window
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

def March (μ : Measure E) (c h : ℝ) (W₀ W₁ D₁ : E → ℝ) : Prop :=
  ∃ G : Energy (jumps μ 1 c), Lift (jumps μ 1 c) D₁ G ∧
    ∀ φ P, Test (jumps μ 1 c) φ P → Integrable φ μ →
      E5Tests.dual μ (W₁ - W₀) φ = -h * ⟪G,P⟫

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem march_law (hm : 0 < m) (hs : E6Jump.Step μ bond m h u v G)
    (hv : Integrable v μ) (e j a : ℝ) :
    March μ c h (gap a j v) (gap a j u) (gap e j (pressure m ∘ u)) := by
  refine ⟨_,gap_lift hs.power e j,?_⟩
  intro φ P hP hi
  obtain ⟨M,hM⟩ := hP.bound
  have ht : E6Jump.Trace μ m φ := finite_power
    (le_add_of_nonneg_right (inv_nonneg.mpr hm.le)) hi (B:=M)
    (Eventually.of_forall fun x => by rw [← Real.norm_eq_abs]; exact hM _)
  have eq := hs.equation φ P hP ht
  rw [hP.subtract hs.finite hv,real_inner_smul_left] at eq
  have he : (gap a j u - gap a j v) = fun x => j*(u x - v x) := by
    ext x
    rw [Pi.sub_apply,gap,gap]
    ring
  rw [he,real_inner_smul_left,E5Tests.dual]
  simp_rw [mul_assoc j,← Pi.sub_apply]
  rw [integral_const_mul,← E5Tests.dual,eq]
  ring

theorem fractional_pair (hc : 0 < c) (hu : Limited μ u) (hg : Lift bond u G)
    (hw : Cutoff μ c K R z φ) (hP : Lift bond φ P) :
    ⟪G,P⟫ = ∫ x, u x * response μ c φ x ∂μ := by
  have hi : Integrable (gain 2 α₁) μ :=
    gain_int μ (by unfold exponent; linarith) (by unfold exponent; linarith)
  obtain ⟨B,hB⟩ := hu.2
  rw [translate hc hg hP,move (hw.smooth.of_le (by simp)) hw.compact hi hu.1 hB]

theorem march_estimate (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hc : 0 < c)
    (hA : 0 < A) (hh : 0 < h) (hu : Limited μ D₁)
    (h₀ : ∀ᵐ x ∂μ, x ∈ ball z R → D₁ x ∈ Icc (0:ℝ) A)
    (he : burden μ z R D₁ ≤ A/R)
    (hm : March μ c h W₀ W₁ D₁) (h₁ : Limited μ W₁) (h₂ : Limited μ W₀) :
    E5Tests.dual μ W₀ φ - h*(expense μ c K * (R^dim*A/R)) ≤ E5Tests.dual μ W₁ φ := by
  obtain ⟨G,hG,hv⟩ := hm
  obtain ⟨P,hP⟩ := E6EulerCore.smooth (μ:=μ) (by norm_num : (1:ℝ) ∈ Ioo (0:ℝ) 2)
    hc hw.compact hw.smooth
  have hφ := cutoff_int hw
  have H := hv φ P ⟨hP,hw.compact.exists_bound_of_continuous hw.smooth.continuous⟩ hφ
  rw [fractional_pair hc hu hG hw hP,E5Tests.dual] at H
  simp only [Pi.sub_apply,sub_mul] at H
  rw [integral_sub (h₁.multiply hφ) (h₂.multiply hφ)] at H
  unfold E5Tests.dual
  linarith only [H,mul_le_mul_of_nonneg_left (mass_loss hw hr hc hA hu h₀ he) hh.le]

end NonLocalLib.Application.E5Parabolic
