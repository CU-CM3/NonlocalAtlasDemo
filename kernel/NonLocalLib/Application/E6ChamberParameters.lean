module

public import NonLocalLib.Application.E6ChamberFading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity in the power, the spectral order and the initial datum in the uniform norm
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

theorem System.continuous_family (hr : System hb D σ m J R) (ho : IsOpen Ω)
    (ht : ∀ n, System hb D (S n) (M n) (K n) (A n))
    (hs : Tendsto S atTop (𝓝 σ)) (hm : Tendsto M atTop (𝓝 m))
    (hg : Tendsto g atTop (𝓝 w)) (hv : Tendsto τs atTop (𝓝 t)) :
    Tendsto (fun n => (A n).evolve (τs n) (g n)) atTop (𝓝 (R.evolve t w)) := by
  have h : Converging J K R A :=
    ⟨hr.approx ho,fun n => (ht n).compare ho,hr.limit,fun n => (ht n).limit,
      fun _ hh f => hr.step ho ht hs hm hh f⟩
  exact h.evolve hv hg

theorem Dynamics.uniform (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hd : Realization hb D hσ)
    (hS : ∀ n, S n ∈ Ioo (0:ℝ) 2) (hM : ∀ n, 0 < M n)
    (hi : ∀ n, Realization hb D (hS n)) (ha : ∀ n, Dynamics hb (hS n) (M n) (A n))
    (hs : Tendsto S atTop (𝓝 σ)) (hp : Tendsto M atTop (𝓝 m))
    (hg : Tendsto g atTop (𝓝 w)) (hw : Admissible (volume.restrict Ω) m σ w) :
    TendstoUniformly (fun n t => (A n).evolve t (g n)) (fun t => R.evolve t w) atTop := by
  obtain ⟨J,hJ⟩ := hr.system hm hd
  choose K hK using fun n => (ha n).system (hM n) (hi n)
  refine half_line (hr.continuous ho hm w) ?_ (hr.antitone ho hm w)
    (fun n => (ha n).antitone ho (hM n) (g n)) (hr.fading ho hm hw)
  intro j hj v t hv
  exact hJ.continuous_family (K := K ∘ j) (A := A ∘ j) ho
    (fun n => hK (j n)) (hs.comp hj) (hp.comp hj) (hg.comp hj) hv

#print axioms Dynamics.uniform

end NonLocalLib.Application.E6Cylinder.Trajectories
