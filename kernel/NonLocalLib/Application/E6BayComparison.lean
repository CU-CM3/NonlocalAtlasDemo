module

public import NonLocalLib.Application.E6BayBackward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for weak trajectories without a time derivative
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
    {V : ℝ → chamber volume Ω hσ} {a b t : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

/-- On each positive strip take an L² extension of the pressure and
the integrated equation for smooth, fixed, spatial test functions. The
state need only be continuous in L¹. -/
structure OnStrips (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ)
    (U : ℝ → State₀) : Prop where
  time : Continuous U
  slab : ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ L : Lp (chamber volume Ω hσ) 2 (volume : Measure ℝ),
      (∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂ν₀,
        tr volume hb hσ (L t) x = pressure m (U t x)) ∧
      ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
        Pair (mu σ) (∫ y in Ioc s t, L y) (U t) (U s)

theorem OnStrips.approximate (h : OnStrips hb hσ m U) (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hr : 0 < r)
    (w : bounded (volume.restrict Ω)) (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) :
    phi m δ (J r w).val (U b) - phi m δ (J r w).val (U a) ≤
      ∫ t in Ioc a b, (dist (U t) w.val - phi m δ (J r w).val (U t))/r := by
  obtain ⟨L,hL,hp⟩ := h.slab (a/2) b (half_pos ha) ((half_le_self ha.le).trans hab)
  have hv := (phi_continuous hm δ (J r w).val).comp h.time
  apply integrate_error L (div_pos hδ (mu_pos hσ)) hv
    (((h.time.dist continuous_const).sub hv).div_const r) hab
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (half_pos ha)).filter_mono nhdsWithin_le_nhds]
    with k hk hk'
  have hk₀ : 0 < k := hk
  have ht : Ioc a b ⊆ Ioc (a/2) b := Ioc_subset_Ioc (half_le_self ha.le) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset ht hL] with t ht' hv'
  exact Dirichlet.backward ho hm hJ hk₀ hr hδ hv'
    (hp (t-k) t (by linarith only [ht'.1,hk']) (sub_le_self _ hk₀.le) ht'.2) w

open E6Dissipation

theorem OnStrips.comparison (h : OnStrips hb hσ m U) (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hr : 0 < r)
    (w : bounded (volume.restrict Ω)) (ha : 0 < a) (hb : a ≤ b) :
    dist (U b) (J r w).val - dist (U a) (J r w).val ≤
      ∫ t in Ioc a b, (dist (U t) w.val - dist (U t) (J r w).val)/r := by
  let v := (J r w).val
  let g := w.val
  let F := fun n t => (dist (U t) g - phi m (ε n) v (U t))/r
  let D := fun t => (dist (U t) g+dist (U t) v)/r
  have hD : Continuous D :=
    ((h.time.dist continuous_const).add (h.time.dist continuous_const)).div_const _
  have hi : IntegrableOn D (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hD.intervalIntegrable _ _)
  have ht : Tendsto (fun n => ∫ t in Ioc a b, F n t) atTop
      (𝓝 (∫ t in Ioc a b, (dist (U t) g-dist (U t) v)/r)) := by
    apply tendsto_integral_of_dominated_convergence D (fun n =>
      (((h.time.dist continuous_const).sub
        ((phi_continuous hm (ε n) v).comp h.time)).div_const _).aestronglyMeasurable) hi
    · refine fun n => Eventually.of_forall fun t => ?_
      change ‖(dist (U t) g-phi m (ε n) v (U t))/r‖ ≤ D t
      rw [norm_div,Real.norm_of_nonneg hr.le]
      apply div_le_div_of_nonneg_right _ hr.le
      apply (norm_sub_le _ _).trans
      rw [Real.norm_of_nonneg dist_nonneg]
      exact add_le_add le_rfl (phi_bound hm _ _ _)
    exact Eventually.of_forall fun t =>
      ((phi_limit hm v (U t)).const_sub (dist (U t) g)).div_const r
  exact le_of_tendsto_of_tendsto ((phi_limit hm v (U b)).sub (phi_limit hm v (U a))) ht
    (Eventually.of_forall fun n => h.approximate ho hm hJ hr w (ε_pos n) ha hb)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
