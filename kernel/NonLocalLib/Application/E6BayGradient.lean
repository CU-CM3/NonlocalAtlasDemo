module

public import NonLocalLib.Application.E6BayRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp gradient inequality for the approximating trace test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

def useRamp (φ : tests Ω) (n : ℕ) (δ : ℝ) : tests Ω :=
  ⟨ramp n δ ∘ φ.val,(show Core Ω φ.val from φ.property).compose
    (ramp_smooth n δ) (ramp_zero n δ)⟩

omit [Nontrivial E] in
theorem useRamp_energy (φ : tests Ω) (n : ℕ) (hδ : 0 < δ) (hσ : σ ∈ Ioo (0:ℝ) 2) :
    let Q := embed volume Ω hσ (useRamp φ n δ)
    δ * ‖Q‖^2 ≤ ⟪embed volume Ω hσ φ,Q⟫ := by
  intro Q
  have ha : Core Ω φ.val := φ.property
  have hb := ha.compose (ramp_smooth n δ) (ramp_zero n δ)
  let P := lift volume hσ ha
  let D := lift volume hσ hb
  have he : ∀ᵐ z ∂(volume : Measure E).prod E5Harmonic.vertical, D z =
      deriv (ramp n δ) (φ.val (WithLp.toLp 2 z)) • P z := by
    filter_upwards [lift_ae (μ := volume) hσ ha,lift_ae (μ := volume) hσ hb] with z h₁ h₂
    rw [show D z = _ from h₂,show P z = _ from h₁,ha.field_compose (ramp_smooth n δ)]
  change δ * ‖D‖^2 ≤ ⟪P,D⟫
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner _ _).const_mul δ) (L2.integrable_inner _ _)
  filter_upwards [he] with z hz
  rw [hz,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (ramp_rate n hδ _).1 (sq_nonneg _))
    (ramp_rate n hδ _).2

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
