module

public import NonLocalLib.Application.E5ParabolicReserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower barrier for a positive time gap on the common mesh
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

theorem gap_origin {X : Type*} (f : X → ℝ) : gap 0 1 f = f := by
  ext x
  simp [gap]

theorem Plan.lower (hc : Plan μ c K p q B κ ε)
    (hw : Cutoff μ c K R z φ) (hψ : Window μ 1 c K (R/2) z ψ) (hr : 0 < R)
    (hh : 0 < h) (hA : 0 < A) (ht : Track μ p c h U V)
    (hv : ∀ i, ∀ᵐ x ∂μ, V i x ∈ Icc (0:ℝ) A)
    (hi : B * (R^dim * gauge p A A) ≤ E5Tests.dual μ (U i) φ)
    (hn : n*h ∈ Icc (span p A κ R/2) (span p A κ R)) :
    ∀ᵐ x ∂μ, x ∈ ball z (R/4) → A*(ε/2)^q ≤ V (i+n) x := by
  have he : Side A A 0 1 := .inl ⟨(sub_self A).symm,rfl⟩
  have hs := ht.drop i
  have hw' : B*(R^dim*gauge p A A) ≤ E5Tests.dual μ (gap (0^p) 1 (U (i+0))) φ := by
    rw [Real.zero_rpow hc.exponents.1.ne',gap_origin,Nat.add_zero]
    exact hi
  have h₀ := hc.improve hw hr hh hA le_rfl he hs
    (fun l _ => base_band hc.gain hr hA (hv (i+l))) hw' hψ hn
  rw [gap_origin] at h₀
  exact h₀

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem field_lower_limit (hm : 0 < m)
    (hx : Tendsto X atTop (𝓝 x₀)) {O : Set E}
    (h : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, x ∈ O → a ≤ field m (X i) x) :
    ∀ᵐ x ∂μ, x ∈ O → a ≤ field m x₀ x := by
  obtain ⟨i,hi,hv⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have h₀ : ∀ n : ℕ, ∀ᵐ x ∂μ, (∀ᵐ y ∂μ, y ∈ O → a ≤ field m (X n) y) →
      x ∈ O → a ≤ field m (X n) x := by
    intro n
    by_cases ht : ∀ᵐ y ∂μ, y ∈ O → a ≤ field m (X n) y
    · exact ht.mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ hh => (ht hh).elim
  filter_upwards [hv,ae_all_iff.mpr h₀] with x hx hh
  intro hy
  exact ge_of_tendsto ((pressure_cont hm).continuousAt.tendsto.comp hx)
    ((hi.tendsto_atTop.eventually h).mono fun n hn => hh _ hn hy)

end NonLocalLib.Application.E5Parabolic
