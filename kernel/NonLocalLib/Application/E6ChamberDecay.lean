module

public import NonLocalLib.Application.E6ChamberRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute mass decay and a uniform bound for positive time strips
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {z : Lp ℝ 1 ν}

theorem mass_bound (hz : Cap ν z B) :
    |∫ y, z y ∂ν| ≤ ν.real univ * B := by
  have h := integral_mono_ae (L1.integrable_coeFn z).abs (integrable_const B) hz
  rw [integral_const,smul_eq_mul] at h
  exact abs_integral_le_integral_abs.trans h

theorem norm_bound (hp : 1 ≤ p) (hB : 0 < B) (hz : Cap ν z B) :
    normP ν p z ≤ ν.real univ ^ p⁻¹ * B := by
  have hp' := zero_lt_one.trans_le hp
  have h := integral_mono_ae (finite_power hp (L1.integrable_coeFn z) hz)
    (integrable_const (B^p)) (hz.mono fun y hy => Real.rpow_le_rpow (abs_nonneg _) hy hp'.le)
  rw [integral_const,smul_eq_mul] at h
  have h₀ : 0 ≤ mass ν p z := integral_nonneg fun _ => by positivity
  have he := Real.rpow_le_rpow h₀ h (inv_nonneg.mpr hp'.le)
  rw [Real.mul_rpow measureReal_nonneg (by positivity),← Real.rpow_mul hB.le,
    mul_inv_cancel₀ hp'.ne',Real.rpow_one] at he
  exact he

def amplitude (hm : σ ∈ Ioo (0:ℝ) 2) (m p : ℝ) (x : Lp ℝ 1 (volume.restrict Ω)) :=
  regularity E m p hm * normP ν₀ p x ^ (p * ratio E σ * (decay E m p σ)⁻¹)

theorem Dynamics.mass_control (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hp : 1 ≤ p) (hβ : 0 < E6StepRows.decay E m p σ)
    (hf : Integrable (fun y => |x y|^p) ν₀) (hs : 0 < s) :
    (∀ t ≥ s, Cap ν₀ (R.evolve t x) (amplitude hσ m p x * (s:ℝ)^(-(E6StepRows.decay E m p σ)⁻¹))) ∧
    |∫ y, R.evolve s x y ∂ν₀| ≤ (volume.restrict Ω).real univ *
      (amplitude hσ m p x * (s:ℝ)^(-(E6StepRows.decay E m p σ)⁻¹)) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hx := hr.regularize ho hm hp hβ hf hs
  rw [mul_right_comm (regularity E m p hσ)] at hx
  have hz : 0 ≤ mass ν₀ p x := integral_nonneg fun _ => by positivity
  have h := regularity_pos (hσ := hσ) hm hβ
  refine ⟨fun t ht => hr.cap_later ho hm ht ?_ hx,mass_bound hx⟩
  unfold amplitude normP
  positivity

end NonLocalLib.Application.E6Cylinder.Trajectories
