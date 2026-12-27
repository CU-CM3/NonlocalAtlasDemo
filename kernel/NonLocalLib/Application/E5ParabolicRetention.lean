module

public import NonLocalLib.Application.E5ParabolicMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accumulated loss through the intrinsic time window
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

variable (hc : Plan μ c K p q B κ ε)

variable (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hb : A ≤ b) (hs : Side b A e j)
    (hu : Track μ p c h U V)
    (hV : ∀ i ≤ n, Band μ z R b A ε (V i))
    (hW : B * (R^finrank ℝ E*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U 0)) φ)

namespace Plan
include hc hw hr hh hA hs hu hV hW

theorem budget :
    B * (R^dim*gauge p b A) - n*h*(expense μ c K * (R^dim*A/R)) ≤
      E5Tests.dual μ (gap (e^p) j (U n)) φ := by
  induction n with
  | zero => simpa using hW
  | succ n ih =>
    have hv := hV _ le_rfl
    have he := (hv.tails hs).trans (mul_le_of_le_one_left (div_nonneg hA.le hr.le)
      (by linarith only [hc.small] : ε ≤ 1))
    have h₀ := hu.profile n
    have h₁ := hu.profile (n+1)
    refine le_trans ?_ (march_estimate hw hr hc.jump hA hh (h₁.pressure_bound.gap _ _)
      (hv.gaps hs) he (hu.step n e j) (h₁.state.gap _ _) (h₀.state.gap _ _))
    specialize ih (fun i hi => hV i (Nat.le_succ_of_le hi))
    rw [Nat.cast_succ]
    linarith only [ih]

include hb in
theorem retain (hn : n*h ≤ span p b κ R) :
    B/2 * (R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U n)) φ := by
  have hg := gauge_pos p hA hb
  have he := expense_pos μ hc.jump hc.cost
  refine le_trans ?_ (hc.budget hw hr hh hA hs hu hV hW)
  have ht := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ expense μ c K*(R^dim*A/R))
  have hx : span p b κ R*(expense μ c K*(R^dim*A/R)) =
      κ * expense μ c K * (R^dim*gauge p b A) := by
    unfold span gauge
    field_simp
  rw [hx] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hc.loss (by positivity : 0 ≤ R^dim*gauge p b A)]

#print axioms budget
#print axioms retain
end Plan

end NonLocalLib.Application.E5Parabolic
