module

public import NonLocalLib.Application.E6ChamberFloor
public import NonLocalLib.Application.E6ChamberApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy of the part removed by a smooth positive floor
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

def piece (δ b t : ℝ) := debt δ (t+b) - debt δ b

theorem piece_smooth (δ b : ℝ) : ContDiff ℝ ∞ (piece δ b) :=
  ((debt_smooth δ).comp (contDiff_id.add contDiff_const)).sub contDiff_const

theorem piece_rate (δ b t : ℝ) : deriv (piece δ b) t ∈ Icc (0:ℝ) 1 := by
  have h := ((debt_deriv δ (t+b)).comp t ((hasDerivAt_id' t).add_const b)).sub_const (debt δ b)
  change HasDerivAt (piece δ b) (_ * (1:ℝ)) t at h
  rw [h.deriv,mul_one]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def partTest (a : E6Cylinder.tests (univ : Set E)) (δ b : ℝ) : E6Cylinder.tests (univ : Set E) :=
  ⟨piece δ b ∘ a.val,(show Core univ a.val from a.property).compose
    (piece_smooth δ b) (by simp [piece])⟩

omit [Nontrivial E] in
theorem part_control (hσ : σ ∈ Ioo (0:ℝ) 2) (a : E6Cylinder.tests (univ : Set E)) (δ b : ℝ) :
    let P := interior volume univ hσ a
    let Q := interior volume univ hσ (partTest a δ b)
    ‖Q‖^2 ≤ ⟪P,Q⟫ := by
  intro P Q
  have ha : Core univ a.val := a.property
  have hp := ha.compose (piece_smooth δ b) (by simp [piece])
  have he : ∀ᵐ z ∂cylinder E, Q z =
      deriv (piece δ b) (a.val (WithLp.toLp 2 z)) • P z := by
    filter_upwards [lift_ae (μ := volume) hσ ha,lift_ae (μ := volume) hσ hp] with z h₁ h₂
    rw [show Q z = _ from h₂,show P z = _ from h₁,ha.field_compose (piece_smooth δ b)]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [he] with z hz
  rw [hz,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_le_of_le_one_left (mul_nonneg (piece_rate _ _ _).1 (sq_nonneg _))
    (piece_rate _ _ _).2

end NonLocalLib.Application.E6Cylinder.Trajectories
