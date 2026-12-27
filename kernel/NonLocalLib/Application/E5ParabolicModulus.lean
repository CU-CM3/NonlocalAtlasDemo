module

public import NonLocalLib.Application.E5ParabolicDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder estimates on the whole positive-time strip for bounded data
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

variable (Z : Constants μ c m) {v₀ v₁ : E → ℝ}

variable {P₀ : ℝ≥0 → E → ℝ}
  (hP : ∀ s : ℝ≥0, Realized μ (field m (F s w₀).val) (P₀ s))

namespace Flow
include hf hb hP

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem range (s : ℝ≥0) (x : E) : P₀ s x ∈ Icc (0:ℝ) (B^m) :=
  (hP s).range x (field_range hf.power (hf.bounds hb s).1 (hf.bounds hb s).2)

theorem pressure_holder (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ s₀ s₁ : ℝ≥0, t ≤ (s₀:ℝ) → t ≤ (s₁:ℝ) → ∀ x y : E,
      dist (P₀ s₀ x) (P₀ s₁ y) ≤ C * separation s₀ s₁ x y ^ Z.α := by
  let A := B^m
  have ha := Real.rpow_pos_of_pos hb.pos m
  have hp := inv_pos.mpr hf.power
  let R := Z.lengthScale A t
  have hr : 0 < R := Z.length_pos ha ht
  have he : span m⁻¹ A Z.κ R = t := Z.length_exact ha
  have hξ := fraction_pos m⁻¹
  have hξ' : fraction m⁻¹ < 1 := (fraction_le hp).trans_lt (by norm_num)
  let L := min (R/2) (t/2)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨A/(fraction m⁻¹*L)^Z.α,div_pos ha (Real.rpow_pos_of_pos (mul_pos hξ hl) _),?_⟩
  intro s₀ s₁ hs₀ _ x y
  apply geometric_bound ⟨hξ,hξ'⟩ Z.reduce.shrink.1.le Z.exponent.1 Z.decay hl ha
    (separation_nn s₀ s₁ x y)
  · intro hd
    obtain ⟨rfl,rfl⟩ := separation_zero hd
    exact dist_self _
  · have hx := hf.range hb hP s₀ x
    have hy := hf.range hb hP s₁ y
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  intro n hd
  obtain ⟨h₀,h₁,h₂⟩ := nearby hp hr he hd
  have h₃ : span m⁻¹ A Z.κ R ≤ max (s₀:ℝ) (s₁:ℝ) :=
    he.trans_le (hs₀.trans (le_max_left _ _))
  exact (hf.oscillation hb Z.reduce Z.plan Z.windows hr h₃ h₀ h₁).points
    (hP s₀) (hP s₁) (mem_ball_self (radius_pos hr n)) h₂

theorem holder (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ s₀ s₁ : ℝ≥0, t ≤ (s₀:ℝ) → t ≤ (s₁:ℝ) → ∀ x y : E,
      dist ((P₀ s₀ x)^m⁻¹) ((P₀ s₁ y)^m⁻¹) ≤ C * separation s₀ s₁ x y ^ Z.rate := by
  obtain ⟨C,hC,h⟩ := hf.pressure_holder hb Z hP ht
  have hA := Real.rpow_pos_of_pos hb.pos m
  have hp := inv_pos.mpr hf.power
  refine ⟨_,inverseRate_pos hp hC hA,?_⟩
  exact fun s₀ s₁ h₀ h₁ x y => inverse_bound hp hC hA (hf.range hb hP _ _)
    (hf.range hb hP _ _) (separation_nn _ _ _ _) (h s₀ s₁ h₀ h₁ x y)

#print axioms holder
end Flow

end NonLocalLib.Application.E5Parabolic
