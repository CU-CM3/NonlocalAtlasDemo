module

public import NonLocalLib.Application.E5ParabolicPressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The existing Euler resolvent furnishes the required pressure trajectory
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

structure Flow (μ : Measure E) (c m : ℝ) (J : Resolver μ)
    (F : ℝ≥0 → bounded μ → bounded μ) : Prop where
  jump : 0 < c
  power : 0 < m
  solve : Stationary μ (jumps μ 1 c) m J
  dense : Approx J
  limit : Limit J F

structure Datum (μ : Measure E) (B : ℝ) (w₀ : bounded μ) : Prop where
  pos : 0 < B
  sign : 0 ≤ᵐ[μ] (w₀.val : E → ℝ)
  bound : Cap μ w₀.val B

def layer (J : Resolver μ) (w₀ : bounded μ) (h : ℝ) (n : ℕ) : Lp ℝ 1 μ :=
  ((J h)^[n] w₀).val

namespace Flow
variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)
include hf hb

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem levels (hh : 0 < h) (n : ℕ) :
    0 ≤ᵐ[μ] (layer J w₀ h n : E → ℝ) ∧ Cap μ (layer J w₀ h n) B := by
  refine ⟨?_,E6EulerConvergence.cap hf.power hf.solve hh _ hb.pos.le hb.bound n⟩
  induction n with
  | zero => exact hb.sign
  | succ n ih =>
    obtain ⟨G,hG⟩ := hf.solve h hh ((J h)^[n] w₀)
    rw [layer,Function.iterate_succ_apply']
    exact E6Elliptic.nonnegative hf.power hh (L1.integrable_coeFn _) hG ih

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem pressure_track (hh : 0 < h) :
    Track μ m⁻¹ c h (fun n => layer J w₀ h n) (fun n => field m (layer J w₀ h n)) := by
  constructor
  · exact fun n => profile_of hf.power (hf.levels hb hh n).1 (hf.levels hb hh n).2
  intro n e j
  obtain ⟨G,hG⟩ := hf.solve h hh ((J h)^[n] w₀)
  unfold layer
  rw [Function.iterate_succ_apply']
  exact march_law hf.power hG (L1.integrable_coeFn _) e j (e^(m⁻¹))

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem fields (hh : 0 < h) (n : ℕ) :
    ∀ᵐ x ∂μ, field m (layer J w₀ h n) x ∈ Icc (0:ℝ) (B^m) :=
  field_range hf.power (hf.levels hb hh n).1 (hf.levels hb hh n).2

end Flow

end NonLocalLib.Application.E5Parabolic
