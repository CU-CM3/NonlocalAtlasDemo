module

public import NonLocalLib.Application.E5ParabolicAdvance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimensionless choices for one-sided pressure improvement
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

def span (p b κ R : ℝ) := κ*b^(p-1)*R

theorem span_pos (p : ℝ) (hb : 0 < b) (hk : 0 < κ) (hR : 0 < R) :
    0 < span p b κ R := by unfold span; positivity

def leftMass (μ : Measure E) (p : ℝ) := lower p / 2 * (1/4:ℝ)^dim * vol μ

omit [BorelSpace E] [Nontrivial E] in
theorem leftMass_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p) :
    0 < leftMass μ p := by
  have := vol_pos μ
  have := lower_pos hp
  unfold leftMass
  positivity

structure Plan (μ : Measure E) (c K p q B κ ε : ℝ) : Prop where
  jump : 0 < c
  cost : 0 < K
  exponents : PowerPair p q
  quota : 0 < B
  length : 0 < κ
  loss : κ * expense μ c K ≤ B/2
  gain : 0 < ε
  small : ε ≤ 1/2
  balance : ∃ τ D : ℝ, 0 < τ ∧ τ ≤ 1/2 ∧
    speed p q*τ*vol μ ≤ B/4 ∧ D = B/4*τ^q / price p ∧
    ε*(4*K) + speed p q*(ε/κ) < 2*c*((D-ε*vol μ)/spread E - spread E*ε)

omit [BorelSpace E] [Nontrivial E] in
theorem plan_for (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hK : 0 < K)
    (hpq : PowerPair p q) (hB : 0 < B) (hk : 0 < κ) (hl : κ * expense μ c K ≤ B/2) :
    ∃ ε, Plan μ c K p q B κ ε := by
  have hs := hpq.speed_pos
  have hv := vol_pos μ
  let τ := min (1/2) (B/4 / (speed p q * vol μ))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : speed p q * τ * vol μ ≤ B/4 := by
    rw [mul_comm (speed p q),mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let D := B/4*τ^q/price p
  have hp := price_pos hpq.1
  have hd : 0 < D := by unfold D; positivity
  have he := spread_pos E
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0,
      x*(4*K)+speed p q*(x/κ) < 2*c*((D-x*vol μ)/spread E-spread E*x) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply Filter.Tendsto.eventually_lt
      (show ContinuousAt (fun x : ℝ => x*(4*K)+speed p q*(x/κ)) 0 by fun_prop)
      (show ContinuousAt (fun x : ℝ => 2*c*((D-x*vol μ)/spread E-spread E*x)) 0 by fun_prop)
    simp only [zero_mul,zero_div,mul_zero,add_zero,sub_zero]
    positivity
  have h' : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h'' := (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨ε,hε,he',he''⟩ := (h.and (h'.and h'')).exists
  exact ⟨ε,hc,hK,hpq,hB,hk,hl,he',he'',τ,D,ht,min_le_left _ _,ht',rfl,hε⟩

end NonLocalLib.Application.E5Parabolic
