module

public import NonLocalLib.Application.E6BayLinearTravel
public import NonLocalLib.Application.E6BayNonlinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-time boundedness and uniform L¹ speed on each strip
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

theorem restart (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hf : Admissible (volume.restrict Ω) m σ x) :
    Restart R (fun t => R.evolve t.toNNReal x) := by
  constructor
  · intro t ht
    obtain ⟨p,hp,hβ,hi⟩ := choose_p hσ.1 hm hf
    have h := hr.regularize ho hm hp hβ hi (Real.toNNReal_pos.mpr ht)
    exact memLp_top_of_bound (Lp.aestronglyMeasurable _) _
      (h.mono fun _ hx => by rwa [Real.norm_eq_abs])
  intro s hs t ht
  rw [← R.add]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr ht.le),Real.coe_toNNReal _ hs.le,
    Real.coe_toNNReal _ (hs.trans ht).le,sub_add_cancel]

theorem strip_speed (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hf : Admissible (volume.restrict Ω) m σ x) (ha : 0 < a) :
    ∃ L : ℝ, ∀ t ≥ a, ∀ s ≥ t, ‖R.evolve s.toNNReal x - R.evolve t.toNNReal x‖ ≤ L*(s-t) := by
  obtain ⟨J,Z,hJ,hT⟩ := hr.resolvents
  by_cases hn : m = 1
  · subst m
    let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let _ : TopologicalSpace.SeparableSpace (chamber volume Ω hσ) := separable volume Ω hσ
    have hk := restart hr ho hm hf
    obtain ⟨D,hD⟩ := hk.control (hJ.scheme ho hm) hT (half_pos ha)
    refine ⟨D (a/2) / (a/2) + (volume.restrict Ω).real univ,?_⟩
    intro t ht s hs
    rcases hs.eq_or_lt with he|he
    · subst s
      simp
    have h := hk.linear (half_pos ha) hD (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] :
      2*(a/2) ≤ t) (sub_pos.mpr he)
    rwa [add_sub_cancel,dist_eq_norm] at h
  refine ⟨speed m a ‖x‖,?_⟩
  intro t ht s hs
  exact travel (scale_law ho hm hJ hT hn x) hn
    ((hr.continuous ho hm x).comp continuous_real_toNNReal) ha ht hs

theorem strip_velocity (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hf : Admissible (volume.restrict Ω) m σ x) (ha : 0 < a) :
    HasVelocity (volume.restrict Ω) a (fun t => R.evolve t.toNNReal x) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (chamber volume Ω hσ) := separable volume Ω hσ
  obtain ⟨J,Z,hJ,hT⟩ := hr.resolvents
  obtain ⟨L,hL⟩ := strip_speed hr ho hm hf ha
  obtain ⟨D,hD⟩ := (restart hr ho hm hf).control (hJ.scheme ho hm) hT ha
  exact velocity_from_cost hm hD hL

#print axioms strip_velocity

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
