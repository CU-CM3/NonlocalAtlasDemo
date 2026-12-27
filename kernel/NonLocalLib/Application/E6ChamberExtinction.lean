module

public import NonLocalLib.Application.E6ChamberCountdown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass decay and finite extinction for the complete data range of Theorem 4.1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

/-- No sign, initial bound or dissipation inequality is assumed. First
regularize for one unit of time. The sequence of subsequent halving times
is summable exactly in the fast diffusion range. -/
theorem Dynamics.extinction (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hm' : m < 1) (hf : Admissible (volume.restrict Ω) m σ x) :
    ∃ T > (0:ℝ≥0), ∀ t ≥ T, R.evolve t x = 0 := by
  obtain ⟨p,hp,hβ,hi⟩ := choose_p hσ.1 hm hf
  obtain ⟨hc,_⟩ := hr.mass_control ho hm hp hβ hi one_pos
  let a := amplitude hσ m p x * ((1:ℝ≥0):ℝ)^(-(decay E m p σ)⁻¹)
  have hc' : Cap ν₀ (R.evolve 1 x) (|a|+1) :=
    (hc 1 le_rfl).mono fun _ h =>
      h.trans ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨T,hT,ht⟩ := hr.vanish ho hm hm' hp hβ (by positivity) hc'
  refine ⟨T+1,add_pos hT one_pos,fun t he => ?_⟩
  obtain ⟨s,rfl⟩ := exists_add_of_le he
  rw [add_right_comm,R.add]
  exact ht (T+s) (le_add_of_nonneg_right bot_le)

#print axioms Dynamics.extinction

end NonLocalLib.Application.E6Cylinder.Trajectories
