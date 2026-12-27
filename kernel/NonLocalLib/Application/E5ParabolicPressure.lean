module

public import NonLocalLib.Application.E5ParabolicSequence
public import NonLocalLib.Application.E6EulerContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pressure of nonnegative bounded states and paired L¹ limits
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

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

def field (m : ℝ) (x₀ : Lp ℝ 1 μ) : E → ℝ := pressure m ∘ x₀

theorem pressure_cont (hm : 0 < m) : Continuous (pressure m) := by
  unfold pressure
  fun_prop (disch:=positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedAddCommGroup E] in
theorem field_range (hm : 0 < m) (hx : 0 ≤ᵐ[μ] (x₀ : E → ℝ)) (hB : Cap μ x₀ B) :
    ∀ᵐ x ∂μ, field m x₀ x ∈ Icc (0:ℝ) (B^m) := by
  filter_upwards [hx,hB] with x hx hb
  change 0 ≤ x₀ x at hx
  rw [field,Function.comp_apply,E6Dissipation.pos_pressure hm hx]
  exact ⟨Real.rpow_nonneg hx _,Real.rpow_le_rpow hx ((le_abs_self _).trans hb) hm.le⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem profile_of (hm : 0 < m) (hx : 0 ≤ᵐ[μ] (x₀ : E → ℝ)) (hB : Cap μ x₀ B) :
    Profile μ m⁻¹ x₀ (field m x₀) := by
  have hi := (Lp.stronglyMeasurable x₀).measurable
  refine ⟨⟨hi,B,hB⟩,⟨(pressure_cont hm).measurable.comp hi,B^m,?_⟩,?_⟩
  · filter_upwards [field_range hm hx hB] with x ha
    exact (abs_of_nonneg ha.1).trans_le ha.2
  filter_upwards [hx,field_range hm hx hB] with x hx ha
  refine ⟨ha.1,?_⟩
  change 0 ≤ x₀ x at hx
  rw [field,Function.comp_apply,E6Dissipation.pos_pressure hm hx,Real.rpow_rpow_inv hx hm.ne']

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem field_limit (hm : 0 < m) (hx : Tendsto X atTop (𝓝 x₀)) (hy : Tendsto Y atTop (𝓝 y₀))
    (hn : ∀ᶠ n in atTop, Narrow μ z R L (field m (X n)) (field m (Y n))) :
    Narrow μ z R L (field m x₀) (field m y₀) := by
  obtain ⟨i,hi,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨l,hl,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (hy.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have h := hi.tendsto_atTop.comp hl.tendsto_atTop
  exact Narrow.limit (U:=fun n => field m (X (i (l n)))) (V:=fun n => field m (Y (i (l n))))
    (h₁.mono fun x hx => ((pressure_cont hm).tendsto _).comp (hx.comp hl.tendsto_atTop))
    (h₂.mono fun x hy => ((pressure_cont hm).tendsto _).comp hy) (h.eventually hn)

end NonLocalLib.Application.E5Parabolic
