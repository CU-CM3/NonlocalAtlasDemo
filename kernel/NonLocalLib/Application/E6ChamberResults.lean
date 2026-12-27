module

public import NonLocalLib.Application.E6ChamberParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Theorem 4.2, including uniform dependence on the entire time axis

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
pp. 11–13 and 17. SHA256
0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.

The cylinder test formulation in Definition 4.2 is used, with the
strong time derivative in Definition 6.1. For (v) the common spectral
operator is specified by the Dirichlet eigenbasis and the trace energy
identity on pp. 11–12 (Realization). The equivalence of the spectral
and extension descriptions is background to the choice of operator.
Neither the construction of the Dirichlet spectrum nor existence of
a strong solution (Theorem 4.1) is asserted here.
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

open E6StepRows E6StepIteration Module
variable {w : Lp ℝ 1 (volume.restrict Ω)} {g : ℕ → Lp ℝ 1 (volume.restrict Ω)}

-- claim: E6-t4-2@1
/-- The flow agrees with every strong solution of the bounded-domain
problem. It satisfies the smoothing, mass, extinction, order and norm
estimates (i)–(iv). For (v) the fractional powers use one Dirichlet
spectrum. Joint convergence above the critical power holds uniformly
for all nonnegative times, including the initial time. -/
theorem dirichlet_properties (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    ∃ R : Run₀, Estimates Ω hσ m R ∧
      (∀ (U : ℝ → State₀) (V : ℝ → chamber volume Ω hσ), StrongPath hb m U V →
        ∀ t : ℝ≥0, U t = R.evolve t (U 0)) ∧
      (max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ) < m →
        ∀ D : Modes (Base (volume.restrict Ω)), Realization hb D hσ →
        ∀ S M : ℕ → ℝ, ∀ hS : ∀ n, S n ∈ Ioo (0:ℝ) 2,
        (∀ n, Realization hb D (hS n)) → (∀ n, 0 < M n) →
        Tendsto S atTop (𝓝 σ) → Tendsto M atTop (𝓝 m) →
        ∀ (U : ℕ → ℝ → State₀) (V : ∀ n, ℝ → chamber volume Ω (hS n)),
        (∀ n, StrongPath hb (M n) (U n) (V n)) →
        ∀ f : State₀, Tendsto (fun n => U n 0) atTop (𝓝 f) →
        TendstoUniformly (fun n (t : ℝ≥0) => U n t) (fun t => R.evolve t f) atTop) := by
  obtain ⟨R,hR,he,hi⟩ := fixed_order ho hb hσ hm
  refine ⟨R,he,hi,?_⟩
  intro hc D hd S M hS hD hM hs hp U V hU f hf
  choose A hA using fun n => dynamics ho hb (hS n) (hM n)
  have hx : (fun n (t : ℝ≥0) => U n t) = (fun n t => (A n).evolve t (U n 0)) :=
    funext fun n => funext ((hU n).evolve ho (hM n) (hA n))
  rw [hx]
  exact hR.uniform ho hm hd hS hM hD hA hs hp hf (fun h => (hc.not_ge h).elim)

#print axioms dirichlet_properties

end NonLocalLib.Application.E6Cylinder.Trajectories
