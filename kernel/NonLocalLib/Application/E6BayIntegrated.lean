module

public import NonLocalLib.Application.E6BaySeparation
public import NonLocalLib.Application.E6BayUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint identity on a shifted bounded orbit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

variable {q : ℝ≥0 → bounded ν} {W : Curve H} {b : ℝ}

theorem equation_endpoints [CompleteSpace H] (he : Equation T c q W) (P : H)
    (hc : Continuous fun t : ℝ => data (q t.toNNReal)) (hab : a ≤ b) :
    ⟪data (q b.toNNReal),T P⟫ - ⟪data (q a.toNNReal),T P⟫ =
      -(c * ⟪∫ s in Ioc a b, W s,P⟫) := by
  have hi : Integrable W (volume.restrict (Ioc a b)) :=
    ((Lp.memLp W).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have h := Distribution.integrate (hc.inner continuous_const) hab
    ((hi.inner_const (𝕜 := ℝ) P).const_mul c) (separated he P)
  rw [integral_const_mul] at h
  have h' : (∫ s in Ioc a b, ⟪W s,P⟫) = ⟪∫ s in Ioc a b, W s,P⟫ := by
    rw [real_inner_comm P (∫ s in Ioc a b, W s),← integral_inner hi]
    exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
  rw [h'] at h
  rw [← h,neg_sub]

section Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable [IsFiniteMeasure (volume.restrict Ω)]

theorem base_action (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (f : bounded (volume.restrict Ω)) (φ : tests Ω) :
    ⟪data f,tr volume hb hσ (embed volume Ω hσ φ)⟫ = lin ν₀ (foot φ.val) f.val := by
  rw [L2.inner_def,lin]
  apply integral_congr_ae
  filter_upwards [data_ae f,tr_test_ae (μ := volume) ho hb hσ φ] with x hx hy
  rw [Real.inner_apply,hx,hy,mul_comm]

theorem orbit_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {w : ℝ≥0 → bounded (volume.restrict Ω)} {G : Curve (chamber volume Ω hσ)}
    (he : Equation (tr volume hb hσ) (mu σ) w G)
    (hc : Continuous fun t : ℝ => data (w t.toNNReal)) (hab : a ≤ b) :
    Pair (mu σ) (∫ s in Ioc a b, G s) (w b.toNNReal).val (w a.toNNReal).val := by
  intro φ
  simpa only [base_action ho hb hσ] using equation_endpoints he (embed volume Ω hσ φ) hc hab

end Domain

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
