module

public import NonLocalLib.Application.E6ChamberDecrease
public import NonLocalLib.Application.E6ChamberExtinction
public import NonLocalLib.Application.E6ContinueIdentify
public import NonLocalLib.Application.E6ContinueDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong solutions in the half-cylinder weak formulation

ArXiv:1104.0306v1, pp. 12–13 and 17. The time derivative is an
essentially bounded L¹-valued density on each strip. Neither smoothing
nor the implicit approximation is included in the definition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U Q : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

omit [Nontrivial E] in
/-- The boundary action on a single test is continuous in L¹. -/
theorem linear_test (a : tests Ω) :
    ∃ L : Lp ℝ 1 (volume.restrict Ω) →L[ℝ] ℝ, ∀ u, L u = lin ν₀ (foot a.val) u := by
  have ha : Core Ω a.val := a.property
  obtain ⟨C,hC⟩ := ha.compact.exists_bound_of_continuous ha.smooth.continuous
  have hk : E6TimePairing.Bounded (foot a.val) C :=
    ⟨ha.foot_cont.measurable,fun x => hC (base x)⟩
  let F : Lp ℝ 1 (volume.restrict Ω) →ₗ[ℝ] ℝ := {
    toFun := lin ν₀ (foot a.val)
    map_add' := by
      intro u v
      rw [lin,lin,lin,← integral_add (hk.finite u) (hk.finite v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v] with x hx
      rw [hx,Pi.add_apply,add_mul]
    map_smul' := by
      intro t u
      rw [lin,lin,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul t u] with x hx
      rw [hx,Pi.smul_apply,smul_eq_mul,mul_assoc] }
  have hc (u) : ‖F u‖ ≤ C * ‖u‖ := by
    have h : |F u - F 0| ≤ dist u 0 * C := hk.estimate _ _
    rwa [map_zero,sub_zero,dist_zero_right,← Real.norm_eq_abs,mul_comm] at h
  exact ⟨F.mkContinuous C hc,fun _ => rfl⟩

/-- Definition 4.2 restricted to separated smooth cylinder tests and
Definition 6.1 on positive strips. Only these tests are needed. Negative
times are unused except for a continuous extension by the initial state. -/
structure StrongPath (hb : Bornology.IsBounded Ω) (m : ℝ)
    (U : ℝ → Lp ℝ 1 (volume.restrict Ω)) (V : ℝ → chamber volume Ω hσ) : Prop where
  time : Continuous U
  velocity : ∀ a > 0, HasVelocity (volume.restrict Ω) a U
  local_energy : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp V 2 (volume.restrict (Ioc a b))
  trace : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂volume.restrict Ω,
    tr volume hb hσ (V t) x = pressure m (U t x)
  weak : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ φ : tests Ω, ∀ η,
    Distribution.TimeTest a b η →
    (∫ t in Ioc a b, lin (volume.restrict Ω) (foot φ.val) (U t) * deriv η t) =
      ∫ t in Ioc a b, (mu σ * ⟪V t,embed volume Ω hσ φ⟫) * η t

end NonLocalLib.Application.E6Cylinder.Trajectories
