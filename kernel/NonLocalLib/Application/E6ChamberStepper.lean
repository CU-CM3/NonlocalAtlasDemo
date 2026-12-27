module

public import NonLocalLib.Application.E6ChamberMultiplier
public import NonLocalLib.Application.E6ChamberElliptic
public import NonLocalLib.Application.E6ChamberProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous changes of diffusion power and spectral order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

open E6Continue
open E6Continue.Clock (mu mu_pos)
open E6Mild (Resolver width)
open NonLocalLib.Kernel ContractiveExtension E6StepMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

variable {D : Modes (Base (volume.restrict Ω))}
  {J : Resolver (volume.restrict Ω)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}

open E6EulerContinuity E6EulerConvergence E6EulerGrid
local notation "Run₀" => Flow (bounded (volume.restrict Ω))
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {M S : ℕ → ℝ} {K : ℕ → Resolver (volume.restrict Ω)}
    {A : ℕ → Flow (bounded (volume.restrict Ω))}
    {r p : ℝ} {τ t : ℝ≥0} {τs : ℕ → ℝ≥0}

/-- A single system at fixed order and exponent, with the operator
specified by its Dirichlet data. The step and flow are constructed,
not part of the data of the parabolic problem. -/
structure System (hb : Bornology.IsBounded Ω) (D : Modes (Base (volume.restrict Ω)))
    (σ m : ℝ) (J : Resolver (volume.restrict Ω)) (R : Flow (bounded (volume.restrict Ω))) : Prop where
  order : σ ∈ Ioo (0:ℝ) 2
  power : 0 < m
  identity : Realization hb D order
  resolvent : ∃ Z, Resolves volume hb order m J Z
  limit : Limit J R.run

omit [Nontrivial E] in
theorem Dynamics.system (hr : Dynamics hb hσ m R) (hm : 0 < m) (hd : Realization hb D hσ) :
    ∃ J, System hb D σ m J R := by
  obtain ⟨J,Z,hJ,hL⟩ := hr.resolvents
  exact ⟨J,hσ,hm,hd,⟨Z,hJ⟩,hL⟩

theorem System.compare (hr : System hb D σ m J R) (ho : IsOpen Ω) : Compare J := by
  obtain ⟨Z,hZ⟩ := hr.resolvent
  exact hZ.compare ho hr.power

theorem System.approx (hr : System hb D σ m J R) (ho : IsOpen Ω) : Approx J := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨Z,hZ⟩ := hr.resolvent
  exact (hZ.scheme ho hr.power).approx

theorem System.graph [IsFiniteMeasure (volume.restrict Ω)]
    (hr : System hb D σ m J R) (ho : IsOpen Ω) (hh : 0 < h)
    (f : bounded (volume.restrict Ω)) :
    Graph D.basis (D.factor σ h) (data (J h f) - data f) (state hr.power (J h f)) := by
  obtain ⟨Z,hZ⟩ := hr.resolvent
  exact hr.identity.graph ho hr.power hZ hh f

theorem System.step (hr : System hb D σ m J R) (ho : IsOpen Ω)
    (ht : ∀ n, System hb D (S n) (M n) (K n) (A n))
    (hs : Tendsto S atTop (𝓝 σ)) (hm : Tendsto M atTop (𝓝 m))
    (hh : 0 < h) (f : bounded (volume.restrict Ω)) :
    Tendsto (fun n => (K n h f).val) atTop (𝓝 (J h f).val) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  exact elliptic_limit hr.power (fun n => (ht n).power) hm hB
    (fun n => ((ht n).compare ho).bound h hh f B hB.le hf)
    ((hr.compare ho).bound h hh f B hB.le hf) f (hr.graph ho hh f)
    (fun n => (ht n).graph ho hh f) (fun n k => (D.factor_pos (S n) hh k).le)
    (D.factor_limit hs tendsto_const_nhds)

end NonLocalLib.Application.E6Cylinder.Trajectories
