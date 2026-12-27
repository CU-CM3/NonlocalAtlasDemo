module

public import NonLocalLib.Application.E6ChamberFatou
public import NonLocalLib.Application.E6ChamberMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All finite moments decrease between arbitrary times
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral E5Physical Module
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

theorem bounded_moment (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hT : Limit J T)
    (hp : 1 ≤ p) (a : bounded (volume.restrict Ω)) (t : ℝ≥0) :
    mass ν₀ p (T t a).val ≤ mass ν₀ p a.val := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t; rw [hT.start]
  exact (retain (hT.endpt t ht a) hp (fun _ => initial_finite hp _)
    (fun n => moment_grid ho hm hJ (width_pos ht n) hp a (n+1))).2

theorem Dynamics.moment (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hp : 1 ≤ p) (hf : Integrable (fun y => |x y|^p) ν₀) (t : ℝ≥0) :
    Integrable (fun y => |R.evolve t x y|^p) ν₀ ∧ mass ν₀ p (R.evolve t x) ≤ mass ν₀ p x := by
  obtain ⟨a,ha,hc⟩ := E6Continue.truncate x
  obtain ⟨J,Z,hJ,hR⟩ := hr.resolvents
  refine retain ((R.uniform ha).tendsto_at t) hp (fun n => initial_finite hp (R.run t (a n))) ?_
  intro n
  refine (bounded_moment ho hm hJ hR hp (a n) t).trans ?_
  apply integral_mono_ae (initial_finite hp _) hf
  filter_upwards [hc n] with y hy
  exact rpow_le_rpow (abs_nonneg _) hy (zero_le_one.trans hp)

theorem Dynamics.later (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hst : s ≤ t) (hp : 1 ≤ p) (hf : Integrable (fun y => |R.evolve s x y|^p) ν₀) :
    Integrable (fun y => |R.evolve t x y|^p) ν₀ ∧
      normP ν₀ p (R.evolve t x) ≤ normP ν₀ p (R.evolve s x) := by
  obtain ⟨d,rfl⟩ := exists_add_of_le hst
  rw [add_comm,R.add]
  obtain ⟨hi,h⟩ := hr.moment ho hm hp hf d
  exact ⟨hi,rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) h
    (inv_nonneg.mpr (zero_le_one.trans hp))⟩

#print axioms Dynamics.later

end NonLocalLib.Application.E6Cylinder.Trajectories
