module

public import NonLocalLib.Application.E5ParabolicRaising
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided improvement in the latter half of an intrinsic window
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
include hc hw hr hh hA hb hs hu hV hW

theorem propagate (hψ : Window μ 1 c K (R/2) z ψ) (hn : n*h ≤ span p b κ R) :
    ∀ᵐ x ∂μ, x ∈ ball z R →
      A*(ε*(n*h)/span p b κ R)^q*φ x ≤ gap e j (V n) x := by
  have ht := span_pos p (hA.trans_le hb) hc.length hr
  have hε := hc.gain
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_div,
      Real.zero_rpow (zero_lt_one.trans_le hc.exponents.2.1).ne']
    exact ((hV 0 le_rfl).gaps hs).mono fun _ hx h => (hx h).1
  | succ n ih =>
    have hn' : (n:ℝ)*h ≤ (n.succ:ℝ)*h :=
      mul_le_mul_of_nonneg_right (by simp) hh.le
    refine hc.raise hw hr hh hA hb hs hu (hV _ le_rfl) hψ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hε.le) ht.le)
      ((div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left hn hε.le)) ?_
      (hc.retain hw hr hh hA hb hs hu hV hW hn)
      (ih (fun i hi => hV i (Nat.le_succ_of_le hi)) (hn'.trans hn))
    rw [Nat.cast_succ]
    ring

theorem improve (hψ : Window μ 1 c K (R/2) z ψ)
    (hn : n*h ∈ Icc (span p b κ R/2) (span p b κ R)) :
    ∀ᵐ x ∂μ, x ∈ ball z (R/4) → A*(ε/2)^q ≤ gap e j (V n) x := by
  have ht := span_pos p (hA.trans_le hb) hc.length hr
  have hε := hc.gain
  have hd : ε/2 ≤ ε*(n*h)/span p b κ R := by
    rw [le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left hn.1 hε.le]
  filter_upwards [hc.propagate hw hr hh hA hb hs hu hV hW hψ hn.2] with x hx
  intro hy
  specialize hx (ball_subset_ball (by linarith : R/4 ≤ R) hy)
  rw [hw.inside x hy,mul_one] at hx
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd
    (zero_le_one.trans hc.exponents.2.1)) hA.le).trans hx

#print axioms improve
end Plan

end NonLocalLib.Application.E5Parabolic
