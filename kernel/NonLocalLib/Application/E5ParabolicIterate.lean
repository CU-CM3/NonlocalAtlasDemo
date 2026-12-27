module

public import NonLocalLib.Application.E5ParabolicContract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform finite-depth oscillation control on implicit grids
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

variable (hd : Reduction μ q ε δ)

variable (hc : Plan μ c K p q (leftMass μ p) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hu : Track μ p c h U V)

def radius (R : ℝ) (n : ℕ) := (1/8:ℝ)^n * R

def interval (p b κ R : ℝ) (n : ℕ) := fraction p ^ n * span p b κ R

theorem interval_pos (p : ℝ) (hb : 0 < b) (hk : 0 < κ) (hr : 0 < R) (n : ℕ) :
    0 < interval p b κ R n :=
  mul_pos (pow_pos (fraction_pos p) _) (span_pos p hb hk hr)

theorem interval_next (p b κ R : ℝ) (n : ℕ) :
    interval p b κ R (n+1) = fraction p * interval p b κ R n := by
  unfold interval
  rw [pow_succ',mul_assoc]

theorem radius_pos (hr : 0 < R) (n : ℕ) : 0 < radius R n := by
  unfold radius
  positivity

include hd hc hw hr hh hA hu

theorem iterate (ht : span p A κ R ≤ t) (hf : h ≤ interval p A κ R n/4)
    (hV : ∀ i, ∀ᵐ x ∂μ, V i x ∈ Icc (0:ℝ) A) :
    ∃ b, (1-δ)^n*A ≤ b ∧
      span p b κ (radius R n) ∈ Icc (interval p A κ R n) t ∧
      Cylinder μ z p κ ε (radius R n) b ((1-δ)^n*A) t h V := by
  have hp := hc.exponents.1
  have hξ := fraction_pos p
  induction n with
  | zero =>
    simp only [radius,interval,pow_zero,one_mul]
    exact ⟨A,le_rfl,⟨le_rfl,ht⟩,fun i _ => base_band hc.gain hr hA (hV i)⟩
  | succ n ih =>
    have hi := interval_pos p hA hc.length hr n
    have ho : h ≤ interval p A κ R n/4 := by
      rw [interval_next] at hf
      linarith only [hi,hf,mul_le_mul_of_nonneg_right (fraction_le hp) hi.le]
    obtain ⟨b,hb,hT,hC⟩ := ih ho
    have hA' := mul_pos (pow_pos hd.shrink.1 n) hA
    obtain ⟨b',hb',hT',hC'⟩ := contract hd hc hw (radius_pos hr n) hh hA' hu hb
      hT.2 (ho.trans (by linarith [hT.1])) hC
    have he : radius R (n+1) = radius R n/8 := by unfold radius; rw [pow_succ]; ring
    rw [he,interval_next,pow_succ',mul_assoc]
    exact ⟨b',hb',⟨(mul_le_mul_of_nonneg_left hT.1 hξ.le).trans hT'.1,
      hT'.2.trans (by linarith [hT.1,hT.2])⟩,hC'⟩

#print axioms iterate

end NonLocalLib.Application.E5Parabolic
