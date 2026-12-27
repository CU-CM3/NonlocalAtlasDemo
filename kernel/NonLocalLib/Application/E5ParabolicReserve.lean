module

public import NonLocalLib.Application.E5ParabolicCapture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a short window with a positive initial reserve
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

omit [Nontrivial E] [BorelSpace E] in
theorem short_window {u₀ : ℝ≥0 → ℝ} (hc : 0 < c) (hK : 0 < K)
    (hpq : PowerPair p q) (hA : 0 < A) (hr : 0 < R)
    (hw : Continuous (fun s : ℝ≥0 => u₀ s)) (ht : 0 < s₀) (hu : 0 < u₀ s₀) :
    ∃ B κ ε : ℝ, ∃ s₁ : ℝ≥0, Plan μ c K p q B κ ε ∧
      (s₀:ℝ)-(s₁:ℝ) = 3*span p A κ R/4 ∧
      B * (R^dim * gauge p A A) < u₀ s₁ := by
  have hg := gauge_pos p hA le_rfl
  let B := u₀ s₀/2/(R^dim*gauge p A A)
  have hb : 0 < B := by unfold B; positivity
  have he : B * (R^dim*gauge p A A) < u₀ s₀ := by
    unfold B
    rw [div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hu
  have he' := (hw.tendsto s₀).eventually (lt_mem_nhds he)
  obtain ⟨r,h₁,h₂⟩ := Metric.eventually_nhds_iff.mp he'
  have ht' := NNReal.coe_pos.mpr ht
  let M := min r (s₀:ℝ) / (A^(p-1)*R)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨κ,ε,hκ,hP⟩ := short_plan μ hc hK hpq hb hM
  have hT := span_pos p hA hP.length hr
  have hL : span p A κ R ≤ min r (s₀:ℝ) := by
    rw [span,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hκ
  let s₁ : ℝ≥0 := ⟨(s₀:ℝ)-3*span p A κ R/4,by linarith [hL.trans (min_le_right _ _)]⟩
  refine ⟨B,κ,ε,s₁,hP,?_,h₂ (y:=s₁) ?_⟩
  · change (s₀:ℝ)-((s₀:ℝ)-3*span p A κ R/4) = _
    ring
  change |((s₀:ℝ)-3*span p A κ R/4)-(s₀:ℝ)| < r
  rw [abs_lt]
  constructor <;> linarith [hL.trans (min_le_left _ _)]

theorem grid_gap (hh : stepSize i ≤ L/4) (he : (s₀:ℝ)-(s₁:ℝ) = 3*L/4) :
    ∃ n : ℕ, index s₁ i + n = index s₀ i ∧ n*stepSize i ∈ Icc (L/2) L := by
  have ht := stepSize_pos i
  obtain ⟨h₀,h₁⟩ := sample_bounds s₀ i
  obtain ⟨h₂,h₃⟩ := sample_bounds s₁ i
  have hi : index s₁ i ≤ index s₀ i := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact le_of_mul_le_mul_right (by linarith) ht
  refine ⟨_,Nat.add_sub_of_le hi,?_⟩
  rw [Nat.cast_sub hi,sub_mul]
  constructor <;> linarith

end NonLocalLib.Application.E5Parabolic
