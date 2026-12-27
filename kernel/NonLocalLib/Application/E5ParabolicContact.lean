module

public import NonLocalLib.Application.E5ParabolicLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The support and sign of the local comparison test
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

def defect (d : ℝ) (φ u : E → ℝ) (x : E) := d*φ x - u x

def probe (d : ℝ) (φ ψ u : E → ℝ) (x : E) := ψ x * clip (defect d φ u x)

structure Touch (μ : Measure E) (c K R : ℝ) (z : E) (d : ℝ) (φ ψ u : E → ℝ) : Prop where
  inner : Cutoff μ c K R z φ
  outer : Window μ 1 c K (R/2) z ψ
  height : 0 ≤ d
  radius : 0 < R
  sign : ∀ᵐ x ∂μ, x ∈ ball z R → 0 ≤ u x

namespace Touch
variable (hw : Touch μ c K R z d φ ψ u)
include hw

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem size (x : E) : probe d φ ψ u x ∈ Icc (0:ℝ) 1 := by
  have he := hw.outer.range x
  exact ⟨mul_nonneg he.1 (clip_range _).1,
    (mul_le_of_le_one_right he.1 (clip_range _).2).trans he.2⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem support (hx : x ∈ ball z R → 0 ≤ u x) (hv : 0 < probe d φ ψ u x) :
    x ∈ ball z (R/2) ∧ 0 < defect d φ u x ∧ probe d φ ψ u x = clip (defect d φ u x) := by
  have h₁ : x ∈ ball z R := by
    by_contra hn
    have h₂ := hw.outer.outside x (by linarith [show R ≤ dist x z from not_lt.mp hn])
    rw [probe,h₂,zero_mul] at hv
    exact (lt_irrefl _ hv)
  have hp : 0 < defect d φ u x := by
    by_contra! hn
    rw [probe,clip_zero hn,mul_zero] at hv
    exact lt_irrefl _ hv
  have hi : x ∈ ball z (R/2) := by
    by_contra hn
    rw [defect,cutoff_zero hw.inner hn,mul_zero] at hp
    linarith [hx h₁]
  exact ⟨hi,hp,by rw [probe,hw.outer.inside _ hi,one_mul]⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem contact (hp : 0 < defect d φ u x) (hn : 0 ≤ u x) :
    0 < probe d φ ψ u x := by
  have hi : x ∈ ball z (R/2) := by
    by_contra hf
    rw [defect,cutoff_zero hw.inner hf,mul_zero] at hp
    linarith
  rw [probe,hw.outer.inside _ hi,one_mul]
  exact clip_pos hp

theorem test (hc : 0 < c) (hg : Lift bond u G) :
    ∃ W, Test bond (probe d φ ψ u) W ∧ Integrable (probe d φ ψ u) μ := by
  obtain ⟨P,hP⟩ := E6EulerCore.smooth (μ:=μ) (by norm_num : (1:ℝ) ∈ Ioo (0:ℝ) 2)
    hc hw.inner.compact hw.inner.smooth
  obtain ⟨Q,hQ⟩ := E6EulerCore.smooth (μ:=μ) (by norm_num : (1:ℝ) ∈ Ioo (0:ℝ) 2)
    hc hw.outer.compact hw.outer.smooth
  obtain ⟨T,hT⟩ := local_test (difference_lift hg hP d) hQ hw.outer.range
  refine ⟨T,hT,?_⟩
  have hi := hw.outer.smooth.continuous.integrable_of_hasCompactSupport
    (μ:=μ) hw.outer.compact
  apply hi.mono' hT.meas.aestronglyMeasurable
  filter_upwards with x
  change ‖probe d φ ψ u x‖ ≤ ψ x
  rw [Real.norm_eq_abs,abs_of_nonneg (hw.size x).1]
  exact mul_le_of_le_one_right (hw.outer.range x).1 (clip_range _).2

end Touch

end NonLocalLib.Application.E5Parabolic
