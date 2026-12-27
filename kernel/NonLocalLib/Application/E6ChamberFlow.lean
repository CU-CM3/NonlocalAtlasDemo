module

public import NonLocalLib.Application.E6ChamberSmoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Dirichlet contraction semigroup on all signed L¹ data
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

open E6EulerConvergence

omit [Nontrivial E] in
theorem compose_run (hU : Limit J T) (hJ : Compare J)
    (hd : Approx J) (s t : ℝ≥0) (f : bounded (volume.restrict Ω)) : T (s+t) f = T s (T t f) := by
  rcases (show 0 ≤ s from bot_le).eq_or_lt with h|h
  · subst s
    rw [zero_add,hU.start]
  have hst := add_pos_of_pos_of_nonneg h (show 0 ≤ t from bot_le)
  obtain ⟨j,k,he,hj,hk⟩ := E6EulerFlow.split hst
  let a := width (s+t)
  apply Subtype.ext
  apply tendsto_nhds_unique (hU.endpt _ hst f)
  apply near (hJ.mesh hd hU hk (T t f))
  have hr := tendsto_iff_dist_tendsto_zero.mp (hJ.mesh hd hU hj f)
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hr
  intro n
  change dist ((J (a n))^[n+1] f).val ((J (a n))^[k n] (T t f)).val ≤
    dist ((J (a n))^[j n] f).val (T t f).val
  rw [← he n,add_comm (j n),Function.iterate_add_apply]
  exact hJ.close (width_pos hst n) _ _ _

structure Dynamics (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ)
    (R : Flow (bounded (volume.restrict Ω))) : Prop where
  resolvents : ∃ (J : Resolver (volume.restrict Ω))
    (Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ),
    Resolves volume hb hσ m J Z ∧ Limit J R.run

theorem dynamics (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hm : 0 < m) : ∃ R, Dynamics hb hσ m R := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨J,Z,hJ⟩ := resolve volume ho hb hσ hm
  have hc := hJ.compare ho hm
  have hd := (hJ.scheme ho hm).approx
  obtain ⟨V,hV⟩ := hc.construct hd
  let R : Flow (bounded (volume.restrict Ω)) :=
    ⟨bounded_dense _,V,hV.start,compose_run hV hc hd,hc.order_limit hV⟩
  exact ⟨R,⟨J,Z,hJ,hV⟩⟩

theorem Dynamics.continuous (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (f : Lp ℝ 1 (volume.restrict Ω)) : Continuous fun t => R.evolve t f := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨J,Z,hJ,hR⟩ := hr.resolvents
  exact R.time ((hJ.compare ho hm).time (hJ.scheme ho hm).approx hR) f

end NonLocalLib.Application.E6Cylinder.Trajectories
