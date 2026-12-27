module

public import NonLocalLib.Application.E5ParabolicRestart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-time Hölder bounds and positivity after a bounded restart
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

variable {W : ℝ≥0 → Lp ℝ 1 μ} {P₀ : ℝ≥0 → E → ℝ} {a₀ : ℝ≥0}

variable (hw : Restarts μ F W) (hv : Values μ m W P₀)

def OnStrips (α : ℝ) (u : ℝ≥0 → E → ℝ) : Prop :=
  ∀ a > (0:ℝ≥0), ∃ C > (0:ℝ), ∀ s t : ℝ≥0, a ≤ s → a ≤ t →
    ∀ x y : E, dist (u s x) (u t y) ≤ C * dist (s,x) (t,y) ^ α

namespace Flow
include hf hw hv

theorem strip (Z : Constants μ c m) : OnStrips Z.rate (fun s x => (P₀ s x)^m⁻¹) := by
  intro a ha
  let b := a/2
  have hb : 0 < b := half_pos ha
  obtain ⟨B,w,hw',he⟩ := hw b hb
  obtain ⟨C,hC,h⟩ := hf.holder hw' Z (hv.shift hb he) (NNReal.coe_pos.mpr hb)
  have h₀ : b+b = a := add_halves a
  have h₁ (s : ℝ≥0) (hs : a ≤ s) : ∃ t : ℝ≥0, (b:ℝ) ≤ t ∧ s = t+b := by
    have hsb : b ≤ s := (half_lt_self ha).le.trans hs
    refine ⟨s-b,?_,(tsub_add_cancel_of_le hsb).symm⟩
    exact NNReal.coe_le_coe.mpr ((le_tsub_iff_right hsb).mpr (h₀.trans_le hs))
  refine ⟨C,hC,?_⟩
  intro s t hs ht x y
  obtain ⟨s',hs',rfl⟩ := h₁ s hs
  obtain ⟨t',ht',rfl⟩ := h₁ t ht
  specialize h s' t' hs' ht' x y
  rw [← separation_eq,separation,NNReal.coe_add,NNReal.coe_add,add_sub_add_right_eq_sub]
  exact h

theorem strict (ht : 0 < s₀) (hm : 0 < ∫ x, W s₀ x ∂μ) (z : E) :
    0 < (P₀ s₀ z)^m⁻¹ := by
  have ht' := half_pos ht
  obtain ⟨B,w,hb,he⟩ := hw (s₀/2) ht'
  have h₀ := hv.shift ht' he (s₀/2)
  have h₁ := he (s₀/2)
  rw [add_halves] at h₀ h₁
  rw [h₁] at hm
  exact Real.rpow_pos_of_pos (hf.positive hb ht' hm h₀ z) _

#print axioms strip
#print axioms strict
end Flow

end NonLocalLib.Application.E5Parabolic
