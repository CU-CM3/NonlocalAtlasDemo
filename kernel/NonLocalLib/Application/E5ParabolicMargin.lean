module

public import NonLocalLib.Application.E5ParabolicMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pressure integral pays for the space and time cutoffs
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

theorem reward_min (hr : 0 < R) (hu : Limited μ u)
    (hd : d ≤ ε*A) (ht : burden μ z R u ≤ ε * (A/R))
    (hm : D * (R^dim*A) ≤ ∫ x in ball z R, u x ∂μ) :
    ((D-ε*vol μ)/spread E-spread E*ε)*(A/R) ≤ ∫ x, reward z R d u x ∂μ := by
  have hs := spread_pos E
  have hv := vol_pos μ
  rw [(reward_int hu hr).2]
  apply le_trans _ (sub_le_sub
    (mul_le_mul_of_nonneg_right (sub_le_sub hm (mul_le_mul_of_nonneg_right hd
      (by positivity))) (floor_pos E hr).le) (mul_le_mul_of_nonneg_left ht hs.le))
  unfold floorK
  exact le_of_eq (by field_simp)

namespace Plan
include hc

theorem margin (hw : Cutoff μ c K R z φ) (hr : 0 < R)
    (hu : Profile μ p u v) (hV : Band μ z R b A ε v) (hs : Side b A e j)
    (hA : 0 < A) (hb : A ≤ b) (hd : d ≤ ε*A)
    (hW : B/2 * (R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j u) φ) :
    d*(4*K/R) + speed p q*(ε/κ)*(A/R) < 2*c*(∫ x, reward z R d (gap e j v) x ∂μ) := by
  obtain ⟨τ,D,ht,ht',ht'',rfl,hε⟩ := hc.balance
  have hK := hc.cost
  have hm := mass_min hw hr hu hV hs hc.exponents hA hb ht ht' ht'' hW
  have hf := reward_min hr (hu.pressure_bound.gap _ _) hd (hV.tails hs) hm
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num) hc.jump.le))
  rw [← mul_assoc]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hε (by positivity))
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4*K/R)).trans_eq
    (by ring)) le_rfl

end Plan

end NonLocalLib.Application.E5Parabolic
