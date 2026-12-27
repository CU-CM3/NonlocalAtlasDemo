module

public import NonLocalLib.Application.E5ParabolicStrip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating smoothed trajectories to bounded Euler restarts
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

variable {T₀ : ContractiveExtension.Flow (bounded μ)}

theorem of_boundedFlow (hm : 0 < m) (hc : 0 < c) (hT : BoundedFlow (jumps μ 1 c) m J T₀) :
    Flow μ c m J T₀.run :=
  ⟨hc,hm,hT.equation,
    fun f _ hr => E6EulerDense.near (by norm_num : (1:ℝ) ∈ Ioo (0:ℝ) 2)
      hc hm hT.equation f hr,⟨T₀.start,fun t ht f => hT.limit f t ht⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ae_nonneg_iff : 0 ≤ᵐ[μ] (x₀ : E → ℝ) ↔ 0 ≤ x₀ := by
  rw [← Lp.coeFn_le]
  exact eventuallyLE_congr (Lp.coeFn_zero ℝ 1 μ).symm EventuallyEq.rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Flow.order_zero (hf : Flow μ c m J T₀.run) (hx : 0 ≤ x₀) (t : ℝ≥0) :
    0 ≤ᵐ[μ] (T₀.evolve t x₀ : E → ℝ) := by
  have hz : (0 : Lp ℝ 1 μ) ∈ bounded μ :=
    MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 1 μ).symm
  let v : bounded μ := ⟨0,hz⟩
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound v
  have hv : Datum μ A v := ⟨hA,ae_nonneg_iff.mpr le_rfl,ha⟩
  rw [ae_nonneg_iff]
  refine le_trans ?_ (T₀.ordered_map t hx)
  change 0 ≤ T₀.evolve t v.val
  rw [T₀.agree]
  exact ae_nonneg_iff.mp (hf.bounds hv t).1

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Flow.restart (hf : Flow μ c m J T₀.run) (hx : 0 ≤ x₀)
    (he : ∀ t, W t = T₀.evolve t x₀)
    (hs : ∀ t > (0:ℝ≥0), eLpNorm (⇑(W t)) ⊤ μ < ⊤) :
    Restarts μ T₀.run W := by
  intro t ht
  let v : bounded μ := ⟨W t,(memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr (hs t ht)⟩
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound v
  have ho : 0 ≤ᵐ[μ] (W t : E → ℝ) := by rw [he]; exact hf.order_zero hx t
  refine ⟨A,v,⟨hA,ho,ha⟩,fun s => ?_⟩
  rw [he,T₀.add,← he]
  exact T₀.agree s v

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mass_pos (hx : 0 ≤ x₀) (hne : x₀ ≠ 0) : 0 < ∫ x, x₀ x ∂μ := by
  have h := ae_nonneg_iff.mpr hx
  refine (integral_nonneg_of_ae h).lt_of_ne fun h₀ => hne ?_
  exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae h (L1.integrable_coeFn _)).mp
    h₀.symm).trans (Lp.coeFn_zero _ _ _).symm)

end NonLocalLib.Application.E5Parabolic
