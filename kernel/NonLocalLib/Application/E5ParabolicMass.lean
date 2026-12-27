module

public import NonLocalLib.Application.E5ParabolicProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering pressure mass from an oriented integral of the state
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

theorem convert_mass (hw : Cutoff μ c K R z φ) (hr : 0 < R)
    (hu : Profile μ p u v) (hV : Band μ z R b A ε v) (hs : Side b A e j)
    (hpq : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) :
    E5Tests.dual μ (gap (e^p) j u) φ ≤ speed p q * gauge p b A * τ * (R^dim * vol μ) +
      price p * b^(p-1) / τ^q * (∫ x in ball z R, gap e j v x ∂μ) := by
  let : IsFiniteMeasure (μ.restrict (ball z R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := (hu.state.gap (e^p) j).multiply (cutoff_int hw)
  have hg := ((hu.pressure_bound.gap e j).on_ball z R).const_mul (price p*b^(p-1)/τ^q)
  have hf := integrable_const (μ:=μ.restrict (ball z R)) (speed p q*gauge p b A*τ)
  have hm := (integrable_indicator_iff measurableSet_ball).mpr (hf.add hg)
  refine (integral_mono_ae hi hm ?_).trans_eq ?_
  · filter_upwards [hu.graph,hV.inside] with x hx hy
    by_cases hz : x ∈ ball z R
    · rw [indicator_of_mem hz]
      change gap (e^p) j u x * φ x ≤ _ + _
      rw [gap,hx.2]
      exact (mul_le_of_le_one_right (hs.value hpq.1 hb (hy hz)).1 (hw.range x).2).trans
        (hs.convert hpq hA hb ht ht' (hy hz))
    rw [indicator_of_notMem hz,cutoff_zero hw (fun hh => hz (ball_subset_ball (by linarith : R/2 ≤ R) hh)),
      mul_zero]
  rw [integral_indicator measurableSet_ball]
  simp only [Pi.add_apply]
  rw [integral_add hf hg,setIntegral_const,smul_eq_mul,volume_ball μ hr,integral_const_mul,
    mul_comm (R^dim * vol μ)]

theorem mass_min (hw : Cutoff μ c K R z φ) (hr : 0 < R)
    (hu : Profile μ p u v) (hV : Band μ z R b A ε v) (hs : Side b A e j)
    (hpq : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hτ : speed p q*τ*vol μ ≤ B/4)
    (hW : B/2 * (R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j u) φ) :
    B/4*τ^q/price p * (R^dim*A) ≤ ∫ x in ball z R, gap e j v x ∂μ := by
  have hg := gauge_pos p hA hb
  have hP := price_pos hpq.1
  have hb' := hA.trans_le hb
  have hm := hW.trans (convert_mass hw hr hu hV hs hpq hA hb ht ht')
  apply le_of_mul_le_mul_left _ (by positivity : 0 < price p*b^(p-1)/τ^q)
  have he : price p*b^(p-1)/τ^q*(B/4*τ^q/price p * (R^dim*A)) =
      B/4*(R^dim*gauge p b A) := by unfold gauge; field_simp
  rw [he]
  linarith only [hm,mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ R^dim * gauge p b A)]

end NonLocalLib.Application.E5Parabolic
