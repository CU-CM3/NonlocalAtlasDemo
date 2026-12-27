module

public import NonLocalLib.Application.E6BayTranslate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common extension solves every separated cylinder test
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

theorem Companion.weak_path [IsFiniteMeasure (volume.restrict Ω)]
    (h : Companion (tr volume hb hσ) hm (mu σ) R U V)
    (ho : IsOpen Ω) (ht : Continuous U) : WeakPath hb m U V := by
  refine ⟨ht,?_,?_,?_⟩
  · intro a b ha _
    obtain ⟨W,_,hw⟩ := h.earlier a ha
    have hl : MemLp (fun t => W (t-a)) 2 volume :=
      (Lp.memLp W).comp_measurePreserving (measurePreserving_sub_right volume a)
    apply (hl.restrict _).ae_eq
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show Ioc a b ⊆ Ioi a from Ioc_subset_Ioi_self) hw] with t hx
    exact hx.symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    rw [(h.lift t ht').trace]
    exact state_ae hm _
  intro a b ha hab φ η hη
  obtain ⟨W,hW,hw⟩ := h.earlier a ha
  exact translated (U := U) ho hb hW.equation (fun t ht' => (R.agree _ _).symm.trans
    (h.run.shift a ha t ht'))
    hw le_rfl hab φ hη

theorem Companion.strong_path [IsFiniteMeasure (volume.restrict Ω)]
    (h : Companion (tr volume hb hσ) hm (mu σ) R (fun t => R.evolve t.toNNReal x) V)
    (ho : IsOpen Ω) (hr : Dynamics hb hσ m R)
    (hf : Admissible (volume.restrict Ω) m σ x) :
    StrongPath hb m (fun t => R.evolve t.toNNReal x) V :=
  (h.weak_path ho ((hr.continuous ho hm x).comp continuous_real_toNNReal)).strong
    fun _ ha => strip_velocity hr ho hm hf ha

#print axioms Companion.strong_path

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
