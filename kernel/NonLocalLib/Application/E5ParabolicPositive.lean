module

public import NonLocalLib.Application.E5ParabolicLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive mass implies strict positivity at every spatial point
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

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

namespace Flow
include hf hb

theorem positive (ht : 0 < s₀) (hm : 0 < ∫ x, (F s₀ w₀).val x ∂μ)
    (hv : Realized μ (field m (F s₀ w₀).val) v) (z : E) : 0 < v z := by
  obtain ⟨K,hK,hW⟩ := cutoffs μ c
  obtain ⟨R,hr,φ,hφ,h₀⟩ := capture hW z (hf.bounds hb s₀).1 hm
  obtain ⟨_,ψ,_,hψ⟩ := Cutoffs.nested hW z hr
  have hp := inv_pos.mpr hf.power
  have hA := Real.rpow_pos_of_pos hb.pos m
  have hu : Continuous (fun s : ℝ≥0 => observed φ (F s w₀).val) :=
    (observed_cont hφ).comp (hf.limit.time hf.power hf.solve hf.dense w₀)
  obtain ⟨C,κ,ε,s₁,hC,he,hD⟩ := short_window (μ:=μ) (u₀:=fun s => observed φ (F s w₀).val)
    hf.jump hK (pair hp) hA hr hu ht h₀
  have hs := (observed_cont hφ).continuousAt.tendsto.comp (hf.mesh s₁ w₀)
  have hi := span_pos m⁻¹ hA hC.length hr
  let q := max 1 (m⁻¹)⁻¹
  have hn : ∀ᵐ x ∂μ, x ∈ ball z (R/4) → B^m*(ε/2)^q ≤ field m (F s₀ w₀).val x := by
    apply field_lower_limit hf.power (hf.mesh s₀ w₀)
    filter_upwards [stepSize_zero.eventually
      (gt_mem_nhds (by positivity : 0 < span m⁻¹ (B^m) κ R/4)),
      hs.eventually (lt_mem_nhds hD)] with i hh hI
    obtain ⟨n,hn,hn'⟩ := grid_gap hh.le he
    unfold sample
    rw [← hn]
    exact hC.lower hφ hψ hr (stepSize_pos i) hA
      (hf.pressure_track hb (stepSize_pos i)) (hf.fields hb (stepSize_pos i))
      (i:=index s₁ i) hI.le hn'
  have hz := hv.closed_on isOpen_ball (isClosed_Ici (a:=B^m*(ε/2)^q))
    (mem_ball_self (by positivity : 0 < R/4) (x:=z)) hn
  exact lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos (half_pos hC.gain) q)) hz

#print axioms positive
end Flow

end NonLocalLib.Application.E5Parabolic
