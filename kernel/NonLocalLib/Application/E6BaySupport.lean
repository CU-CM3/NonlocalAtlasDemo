module

public import NonLocalLib.Application.E6BayPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact spacetime tests have a strictly positive first time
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

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cutoff_time (h : Test Ω Φ) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ tsupport Φ, a < z.1 := by
  by_cases hs : (tsupport Φ).Nonempty
  · obtain ⟨z,hz,h₀⟩ := h.compact.isCompact.exists_isMinOn hs continuous_fst.continuousOn
    have hp := h.positive z hz
    exact ⟨z.1/2,half_pos hp,fun _ hy => (half_lt_self hp).trans_le (h₀ hy)⟩
  exact ⟨1,one_pos,fun z hz => (hs ⟨z,hz⟩).elim⟩

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem no_velocity (h : Test Ω Φ)
    (he : ∀ z ∈ tsupport Φ, a < z.1) (ht : t ≤ a) (x : E) :
    velocity Φ t x = 0 := by
  have hz : (t,base x) ∉ tsupport (fderiv ℝ Φ) :=
    fun hx => ht.not_gt (he (t,base x) (tsupport_fderiv_subset ℝ hx))
  rw [velocity,(h.chain t x).deriv,image_eq_zero_of_notMem_tsupport hz]
  rfl

def at_base (U : ℝ → State₀) (Φ : ℝ × Space E → ℝ) (t : ℝ) :=
  ∫ x in Ω, U t x * velocity Φ t x

def in_cylinder (V : ℝ → H₀) (Φ : ℝ × Space E → ℝ) (t : ℝ) :=
  ∫ z in {z : E × ℝ | z.1 ∈ Ω}, ⟪(V t).val z,field σ (slice Φ t) z⟫ ∂(volume : Measure E).prod vertical

omit [Nontrivial E] in
theorem in_cylinder_eq (h : Test Ω Φ) {P : ℝ → H₀}
    (he : ∀ t, ⇑(P t).val =ᵐ[(volume : Measure E).prod vertical] field σ (slice Φ t)) (t : ℝ) :
    in_cylinder V Φ t = ⟪V t,P t⟫ := by
  unfold in_cylinder
  rw [Submodule.coe_inner,L2.inner_def]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [he t] with z hz
    rw [hz]
  intro z hz
  have hx : WithLp.toLp 2 z ∉ tsupport (slice Φ t) :=
    fun hh => hz ((h.regular t).lateral _ hh)
  rw [outside (u := slice Φ t) (subset_refl _) hx,inner_zero_right]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
