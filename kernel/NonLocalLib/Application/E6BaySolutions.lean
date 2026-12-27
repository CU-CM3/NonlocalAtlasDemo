module

public import NonLocalLib.Application.E6BayPhysicalWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak and strong solutions for admissible data on a bounded domain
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

/-- The state is unique as a continuous L¹ trajectory. Representatives
of its extension only matter almost everywhere. -/
def CylinderWeak (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2)
    (m : ℝ) (f : State₀) (u : ℝ≥0 → State₀) : Prop :=
  ∃ V : ℝ → chamber volume Ω hσ, SolutionPath hb m f u V

def CylinderStrong (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2)
    (m : ℝ) (f : State₀) (u : ℝ≥0 → State₀) : Prop :=
  CylinderWeak hb hσ m f u ∧ ∀ a > 0, HasVelocity ν₀ a (fun t => u t.toNNReal)

theorem CylinderWeak.unique {u v : ℝ≥0 → State₀} (hu : CylinderWeak hb hσ m f u)
    (hv : CylinderWeak hb hσ m f v) (ho : IsOpen Ω) (hm : 0 < m) : u = v := by
  obtain ⟨_,h⟩ := hu
  obtain ⟨_,k⟩ := hv
  exact h.restrict.strips.unique k.restrict.strips ho hm (h.start.trans k.start.symm)

theorem solution (ho : IsOpen Ω) (hm : 0 < m) (hr : Dynamics hb hσ m R)
    (hf : Admissible (volume.restrict Ω) m σ f) :
    CylinderStrong hb hσ m f (fun t => R.evolve t f) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (chamber volume Ω hσ) := separable volume Ω hσ
  obtain ⟨J,Z,hJ,hT⟩ := hr.resolvents
  obtain ⟨V,hV⟩ := (restart hr ho hm hf).companion (hJ.scheme ho hm) hT
  have hw := hV.strong_path ho hr hf
  exact ⟨⟨V,R.zero _,hr.continuous ho hm _,hw.local_energy,hw.trace,hV.physical ho hr⟩,
    hw.velocity⟩

#print axioms solution

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
