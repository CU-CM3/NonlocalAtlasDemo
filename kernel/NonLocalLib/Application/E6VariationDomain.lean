module

public import NonLocalLib.Application.E6VariationRun
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The exact parameter domain in Section 10.1 and the solution operator

Signed initial data vary in L¹. On the upper-dimensional critical face
the equation is understood via its mild evolution for arbitrary L¹ data.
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

theorem Sequence.evolve (a : Sequence m σ h J M S H R)
    (hT : BoundedFlow (bond E σ) m J T)
    (hF : ∀ n, BoundedFlow (bond E (S n)) (M n) (R n) (F n))
    (ht : Tendsto τs atTop (𝓝 t)) {fs : ℕ → State E} (hf : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun n => (F n).evolve (τs n) (fs n)) atTop (𝓝 (T.evolve t f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨u,hu⟩ := T.denseRange.exists_dist_lt f hq
  change dist f u.val < ε/4 at hu
  have hrun := a.run hT hF ht u
  simp only [← Flow.agree] at hrun
  filter_upwards [Metric.tendsto_nhds.mp hrun (ε/4) hq,Metric.tendsto_nhds.mp hf (ε/4) hq]
    with n hn hn'
  have h₁ := ((F n).nonexpansive (τs n) (fs n) u.val).trans
    (dist_triangle _ f _)
  have h₂ := (T.nonexpansive t u.val f).trans_eq (dist_comm _ _)
  apply (dist_triangle _ ((F n).evolve (τs n) u.val) _).trans_lt
  apply (add_le_add h₁ (dist_triangle _ (T.evolve t u.val) _)).trans_lt
  linarith only [hu,hn,hn',h₂]

/-- Section 10.1, p. 35. The first coordinate is m and the second is σ. -/
def domain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 ∈ Ioo (0:ℝ) 2 ∧
    if 2 < finrank ℝ E then ((finrank ℝ E : ℝ) - p.2)/(finrank ℝ E : ℝ) ≤ p.1
    else max ((finrank ℝ E : ℝ) - p.2) 0 / (finrank ℝ E : ℝ) < p.1}

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem domain_lower (z : domain E) :
    max ((finrank ℝ E : ℝ)-z.val.2) 0 / (finrank ℝ E : ℝ) ≤ z.val.1 := by
  have h := z.property.2.2
  split_ifs at h with hd
  · have hN : (2:ℝ) < (finrank ℝ E : ℝ) := by exact_mod_cast hd
    rwa [max_eq_left (sub_nonneg.mpr (z.property.2.1.2.trans hN).le)]
  exact h.le

theorem dynamics (z : domain E) :
    ∃ J T, BoundedFlow (μ := volume) (bond E z.val.2) z.val.1 J T :=
  E6EulerFlow.fractional (volume : Measure E) z.property.2.1
    (coefficient_pos (E := E) z.property.2.1) z.property.1

def resolver (z : domain E) : Resolver (volume : Measure E) :=
  (dynamics z).choose

def flow (z : domain E) : Flow (bounded (volume : Measure E)) :=
  (dynamics z).choose_spec.choose

theorem solved (z : domain E) :
    BoundedFlow (bond E z.val.2) z.val.1 (resolver z) (flow z) :=
  (dynamics z).choose_spec.choose_spec

theorem systems (z : domain E) : System z.val.1 z.val.2 1 (resolver z) :=
  ⟨z.property.1,z.property.2.1,domain_lower z,zero_lt_one,(solved z).equation⟩

def solution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (z : domain E × State E) : C(ℝ≥0,State E) :=
  ⟨fun t => (flow z.1).evolve t z.2,(flow z.1).time (solved z.1).time z.2⟩

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
