module

public import NonLocalLib.Application.E5ParabolicLayers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the time samples on one common mesh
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

def stepSize (n : ℕ) := E6Mild.width 1 n

def index (s : ℝ≥0) (n : ℕ) := ⌊(s:ℝ)/stepSize n⌋₊

theorem stepSize_pos (n : ℕ) : 0 < stepSize n := width_pos one_pos n

theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) := width_zero 1

theorem sample_bounds (s : ℝ≥0) (n : ℕ) :
    (index s n:ℝ)*stepSize n ∈ Icc ((s:ℝ)-stepSize n) (s:ℝ) := by
  have hh := stepSize_pos n
  unfold index
  refine ⟨?_,(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg s.coe_nonneg hh.le))⟩
  have hi := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((s:ℝ)/stepSize n))
  linarith only [hi]

theorem common_mesh (s : ℝ≥0) : Mesh s stepSize (index s) := by
  refine ⟨stepSize_pos,stepSize_zero,?_⟩
  have ht := tendsto_const_nhds (x:=(s:ℝ)) (f:=atTop (α:=ℕ))
  have hs := ht.sub stepSize_zero
  rw [sub_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht
    (fun n => (sample_bounds s n).1) (fun n => (sample_bounds s n).2)

def sample (J : Resolver μ) (w₀ : bounded μ) (s : ℝ≥0) (n : ℕ) :=
  layer J w₀ (stepSize n) (index s n)

namespace Flow
include hf

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mesh (s : ℝ≥0) (f : bounded μ) : Tendsto (sample J f s) atTop (𝓝 (F s f).val) :=
  hf.limit.mesh hf.power hf.solve hf.dense (common_mesh s) f

include hb
omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem bounds (s : ℝ≥0) :
    0 ≤ᵐ[μ] ((F s w₀).val : E → ℝ) ∧ Cap μ (F s w₀).val B := by
  have ht := hf.mesh s w₀
  obtain ⟨i,_,hi⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨?_,E6StepIteration.closed ht
    (Eventually.of_forall fun n => (hf.levels hb (stepSize_pos n) (index s n)).2)⟩
  have hx : ∀ n, 0 ≤ᵐ[μ] (sample J w₀ s n : E → ℝ) :=
    fun n => (hf.levels hb (stepSize_pos n) (index s n)).1
  filter_upwards [hi,ae_all_iff.mpr hx] with x hx hy
  exact ge_of_tendsto hx (Eventually.of_forall fun n => hy (i n))

end Flow

end NonLocalLib.Application.E5Parabolic
