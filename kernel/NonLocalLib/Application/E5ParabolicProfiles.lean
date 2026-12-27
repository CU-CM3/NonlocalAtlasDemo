module

public import NonLocalLib.Application.E5ParabolicScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pressure bands along an oriented discrete trajectory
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

structure Profile (μ : Measure E) (p : ℝ) (u v : E → ℝ) : Prop where
  state : Limited μ u
  pressure_bound : Limited μ v
  graph : ∀ᵐ x ∂μ, 0 ≤ v x ∧ u x = v x ^ p

structure Track (μ : Measure E) (p c h : ℝ) (U V : ℕ → E → ℝ) : Prop where
  profile : ∀ n, Profile μ p (U n) (V n)
  step : ∀ n e j, March μ c h (gap (e^p) j (U n)) (gap (e^p) j (U (n+1)))
    (gap e j (V (n+1)))

structure Band (μ : Measure E) (z : E) (R b A ε : ℝ) (v : E → ℝ) : Prop where
  inside : ∀ᵐ x ∂μ, x ∈ ball z R → v x ∈ Icc (b-A) b
  tails : ∀ {e j}, Side b A e j → burden μ z R (gap e j v) ≤ ε * (A/R)

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Band.gaps (hb : Band μ z R b A ε v) (hs : Side b A e j) :
    ∀ᵐ x ∂μ, x ∈ ball z R → gap e j v x ∈ Icc (0:ℝ) A := by
  filter_upwards [hb.inside] with x hx
  exact fun h => hs.gap (hx h)

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Track.drop (ht : Track μ p c h U V) (i : ℕ) :
    Track μ p c h (fun n => U (i+n)) (fun n => V (i+n)) :=
  ⟨fun n => ht.profile (i+n),fun n => ht.step (i+n)⟩

theorem choose_side (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hu : Limited μ u)
    (hp : 0 < p) (hA : 0 < A) (hb : A ≤ b) :
    ∃ e j, Side b A e j ∧
      leftMass μ p * (R^dim * gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j u) φ := by
  let a := b-A
  let f := gap (a^p) 1 u
  let g := gap (b^p) (-1) u
  have hi := cutoff_int hw
  have he : E5Tests.dual μ f φ + E5Tests.dual μ g φ = (b^p - a^p) * (∫ x, φ x ∂μ) := by
    unfold E5Tests.dual
    rw [← integral_add ((hu.gap _ _).multiply hi) ((hu.gap _ _).multiply hi),
      ← integral_const_mul]
    congr 1
    ext x
    simp only [gap]
    ring
  have h := mul_le_mul (span_lower hp hA hb) (cut_mass hw hr).1
    (mul_nonneg (by positivity) (vol_pos μ).le)
    (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hb) (sub_le_self _ hA.le) hp.le))
  have h' : 2*(leftMass μ p * (R^dim * gauge p b A)) ≤
      E5Tests.dual μ f φ + E5Tests.dual μ g φ := by
    rw [he]
    apply le_trans _ h
    unfold leftMass gauge
    rw [div_pow,one_pow,div_pow]
    exact le_of_eq (by ring)
  by_cases hl : leftMass μ p * (R^dim * gauge p b A) ≤ E5Tests.dual μ f φ
  · exact ⟨a,1,.inl ⟨rfl,rfl⟩,hl⟩
  exact ⟨b,-1,.inr ⟨rfl,rfl⟩,show _ ≤ E5Tests.dual μ g φ by linarith only [hl,h']⟩

end NonLocalLib.Application.E5Parabolic
