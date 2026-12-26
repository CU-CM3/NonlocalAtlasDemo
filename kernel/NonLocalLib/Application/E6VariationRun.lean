module

public import NonLocalLib.Application.E6VariationGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Simultaneous convergence in time and the equation parameters

Use one nearby resolvent datum, then freeze a sufficiently fine grid
at the limiting time. The moving resolvents have a common error bound
along this grid. No uniform Hölder regularity assumption is imposed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

variable {R : ℕ → Resolver (volume : Measure E)} {u y : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}

theorem err_limit {D : ℝ} {D' : ℕ → ℝ} (ht : Tendsto τs atTop (𝓝 t))
    (hd : Tendsto D' atTop (𝓝 D)) (a r : ℝ) :
    Tendsto (fun n => err (τs n) t a r (D' n)) atTop (𝓝 (err t t a r D)) := by
  have h₀ : Tendsto (fun n => (τs n:ℝ)) atTop (𝓝 (t:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ht
  exact (hd.add (((((h₀.sub_const (t:ℝ)).pow 2).add_const ((t:ℝ)*a)).mul
    ((hd.div_const r).pow 2)).sqrt)).add hd

theorem err_small {D ε : ℝ} (hd : 2*D < ε) (t : ℝ≥0) (r : ℝ) :
    ∃ δ > (0:ℝ), ∀ a, 0 < a → a < δ → err t t a r D < ε := by
  have hc : Continuous (fun a => err t t a r D) := by unfold err; fun_prop
  have he : err t t 0 r D = 2*D := by simp [err,two_mul]
  have hv := hc.continuousAt.eventually (gt_mem_nhds (he.trans_lt hd))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨δ,hδ,fun a ha ha' => hδ' ?_⟩
  rwa [Real.dist_eq,sub_zero,abs_of_pos ha]

theorem Sequence.run (a : Sequence m σ h J M S H R)
    (hT : BoundedFlow (bond E σ) m J T)
    (hF : ∀ n, BoundedFlow (bond E (S n)) (M n) (R n) (F n))
    (ht : Tendsto τs atTop (𝓝 t)) (u : bounded (volume : Measure E)) :
    Tendsto (fun n => ((F n).run (τs n) u).val) atTop (𝓝 (T.run t u).val) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := E6EulerDense.near a.limit.order (coefficient_pos a.limit.order)
    a.limit.power hT.equation u (by positivity : 0 < ε/8)
  let D := dist (J r u).val u.val
  obtain ⟨δ,hδ,hδ'⟩ := err_small (show 2*D < ε/2 by unfold D; linarith only [hr',hε]) t r
  have hU : E6EulerContinuity.Limit J T.run := ⟨T.start,fun t ht u => hT.limit u t ht⟩
  obtain ⟨b,i,hb,hb',hi,hui⟩ := hU.sample t u (lt_min hδ (by positivity : 0 < ε/4))
  have hd := ((a.fixed hr).resolvents u).dist (tendsto_const_nhds (x := u.val))
  have hsmall := (err_limit ht hd b r).eventually
    (gt_mem_nhds (hδ' b hb (lt_of_lt_of_le hb' (min_le_left _ _))))
  have hgrid := Metric.tendsto_nhds.mp (a.iterates hb u i) (ε/4) (by positivity)
  filter_upwards [hsmall,hgrid] with n hn hn'
  have h₁ := (grid_bound (a.term n).power (hF n) hr hb u hi (τs n)).trans_lt hn
  have h₂ := (dist_comm _ _).trans_lt (hui.trans_le (min_le_right _ _))
  apply (dist_triangle _ ((R n b)^[i] u).val _).trans_lt
  apply (add_le_add h₁.le (dist_triangle _ ((J b)^[i] u).val _)).trans_lt
  linarith only [hn',h₂]

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
