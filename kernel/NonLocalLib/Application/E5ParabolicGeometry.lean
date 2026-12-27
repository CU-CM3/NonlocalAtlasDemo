module

public import NonLocalLib.Application.E5ParabolicImprove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A universal spatial reduction and bounds for the next time length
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

def fraction (p : ℝ) := (1/2:ℝ)^p / 8

theorem fraction_pos (p : ℝ) : 0 < fraction p := by unfold fraction; positivity

theorem fraction_le (hp : 0 < p) : fraction p ≤ 1/8 := by
  unfold fraction
  gcongr
  exact Real.rpow_le_one (by norm_num) (by norm_num) hp.le

theorem scale_limits (hp : 0 < p) (ha : a ∈ Icc (1/2:ℝ) 1) :
    a^(p-1) ∈ Icc ((1/2:ℝ)^p) 2 := by
  have ha' := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ha.1
  rw [Real.rpow_sub_one ha'.ne']
  constructor
  · exact (Real.rpow_le_rpow (by norm_num) ha.1 hp.le).trans
      (le_div_self (by positivity) ha' ha.2)
  rw [div_le_iff₀ ha']
  exact (Real.rpow_le_one ha'.le ha.2 hp.le).trans (by linarith [ha.1])

theorem span_shrink (hp : 0 < p) (hk : 0 < κ) (hr : 0 < R)
    (hb : 0 < b) (hb' : b' ∈ Icc (b/2) b) :
    span p b' κ (R/8) ∈ Icc (fraction p * span p b κ R) (span p b κ R / 4) := by
  have hs := scale_limits hp (show b'/b ∈ Icc (1/2:ℝ) 1 from
    ⟨(le_div_iff₀ hb).mpr (by linarith [hb'.1]), div_le_one_of_le₀ hb'.2 hb.le⟩)
  have he : span p b' κ (R/8) = (b'/b)^(p-1)*(span p b κ R / 8) := by
    rw [Real.div_rpow (by linarith [hb'.1] : 0 ≤ b') hb.le]
    unfold span
    field_simp
  have hT := span_pos p hb hk hr
  rw [he]
  unfold fraction
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hs.1 hT.le]
  linarith only [mul_le_mul_of_nonneg_right hs.2 hT.le]

structure Reduction (μ : Measure E) (q ε δ : ℝ) : Prop where
  pos : 0 < δ
  cap : δ ≤ 1/4
  reach : δ ≤ (ε/2)^q
  tails : δ*tailC μ ≤ ε/4

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem reduction (μ : Measure E) (q : ℝ) (hε : 0 < ε) :
    ∃ δ, Reduction μ q ε δ := by
  let D := 1 + |tailC μ|
  have hD : 0 < D := by unfold D; positivity
  let δ := min (min (1/4) ((ε/2)^q)) (ε/4/D)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one)) hδ.le).trans
      ((le_div_iff₀ hD).mp (min_le_right _ _))

end NonLocalLib.Application.E5Parabolic
