module

public import NonLocalLib.Application.E6BayWindow
public import NonLocalLib.Application.E6BaySupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full weak identity with compactly supported spacetime tests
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

variable {x : Lp ℝ 1 (volume.restrict Ω)}

variable {W₀ : Curve (chamber volume Ω hσ)} {hm : 0 < m}
  {q : ℝ≥0 → bounded (volume.restrict Ω)}

open E5Harmonic
variable {Φ : ℝ × Space E → ℝ}

/-- The weighted-gradient version of Definition 4.2 on the entire
positive time axis. No bounds near the initial time are assumed. -/
def PhysicalEquation (U : ℝ → State₀) (V : ℝ → H₀) : Prop :=
  ∀ Φ, Test Ω Φ →
    IntegrableOn (at_base U Φ) (Ioi 0) volume ∧
    IntegrableOn (in_cylinder V Φ) (Ioi 0) volume ∧
    (∫ t in Ioi (0:ℝ), at_base U Φ t) =
      mu σ * ∫ t in Ioi (0:ℝ), in_cylinder V Φ t

theorem Companion.physical [IsFiniteMeasure (volume.restrict Ω)]
    (h : Companion (tr volume hb hσ) hm (mu σ) R U V)
    (ho : IsOpen Ω) (hr : Dynamics hb hσ m R) :
    PhysicalEquation U V := by
  intro Φ hΦ
  obtain ⟨a,ha,he⟩ := cutoff_time hΦ
  obtain ⟨P,hc,hk,hP,hT,hz⟩ := hΦ.path ho hb volume hσ
  obtain ⟨z,hz₁,hz₂,hz₃⟩ := hΦ.differentiate hT
  have hz₄ (t : ℝ) (ht : t ≤ a) : P t = 0 ∧ z t = 0 := by
    refine ⟨hz t ?_,?_⟩
    · rintro ⟨y,hy,rfl⟩
      exact ht.not_gt (he y hy)
    apply Lp.ext
    filter_upwards [hz₂ t,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx h'
    rw [hx,no_velocity hΦ he ht,h',Pi.zero_apply]
  have hA (t : ℝ) (ht : t ≤ a) : at_base U Φ t = 0 := by
    simp [at_base,no_velocity hΦ he ht]
  have hx (t : ℝ) (_ : t > a) (u : bounded (volume.restrict Ω)) (hu : u.val = U t) :
      at_base U Φ t = ⟪data u,z t⟫ := by
    rw [at_base,← hu,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [data_ae u,hz₂ t] with x h₁ h₂
    rw [Real.inner_apply,h₁,h₂,mul_comm]
  obtain ⟨J,Z,hJ,hL⟩ := hr.resolvents
  obtain ⟨h₁,h₂,h₃⟩ := h.window ha hc hk hz₁ hz₃ hz₄ hA hx
    (fun f => (hJ.scheme ho hm).continuous_state hL f one_pos)
  rw [show in_cylinder V Φ = fun t => ⟪V t,P t⟫ from funext (in_cylinder_eq hΦ hP)]
  refine ⟨h₁.integrableOn,h₂.integrableOn,?_⟩
  have hn (t : ℝ) (ht : t ∉ Ioi (0:ℝ)) : t ≤ a := (le_of_not_gt ht).trans ha.le
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hA t (hn t ht)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [(hz₄ t (hn t ht)).1,inner_zero_right])]
  exact h₃

#print axioms Companion.physical

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
