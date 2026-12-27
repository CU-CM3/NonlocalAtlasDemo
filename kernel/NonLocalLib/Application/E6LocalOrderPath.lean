module

public import NonLocalLib.Application.E6LocalOrderGrid
public import NonLocalLib.Application.E6LocalOrderDouble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limit of the fractional evolution and the implicit local Euler scheme
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

def trajectory (m : ℝ) (f : State E) (t : ℝ≥0) :=
  limUnder atTop (fun i => grid m t i f)

theorem Approach.path (a : Approach m h M S H R)
    (hF : ∀ n, BoundedFlow (bond E (S n)) (M n) (R n) (F n))
    (ht : Tendsto τs atTop (𝓝 t)) (hf : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun n => (F n).evolve (τs n) (fs n)) atTop (𝓝 (trajectory m f t)) ∧
    Tendsto (fun i => grid m t i f) atTop (𝓝 (trajectory m f t)) := by
  apply common_limit
  intro ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨u,hu⟩ := (F 0).denseRange.exists_dist_lt f hq
  change dist f u.val < ε/4 at hu
  filter_upwards [a.grid_bounded hF ht u hq] with i hi
  filter_upwards [hi,Metric.tendsto_nhds.mp hf _ hq] with n hn hn'
  have h₁ := ((F n).nonexpansive (τs n) (fs n) u.val).trans (dist_triangle _ f _)
  have h₂ := (a.grid_lip t i).dist_le_mul u.val f
  rw [NNReal.coe_one,one_mul,dist_comm u.val] at h₂
  apply (dist_triangle _ ((F n).evolve (τs n) u.val) _).trans_lt
  apply (add_le_add h₁ (dist_triangle _ (grid m t i u.val) _)).trans_lt
  linarith only [hu,hn,hn',h₂]

theorem Approach.mild (a : Approach m h M S H R)
    (hF : ∀ n, BoundedFlow (bond E (S n)) (M n) (R n) (F n))
    (hc : Continuous (trajectory m f)) : Mild (localJ m) f (trajectory m f) := by
  have hp (t : ℝ≥0) := a.path hF (tendsto_const_nhds (x:=t)) (tendsto_const_nhds (x:=f))
  refine ⟨?_,hc,?_⟩
  · apply tendsto_nhds_unique (hp 0).1
    simp only [Flow.zero]
    exact tendsto_const_nhds
  intro t ht
  apply (hp t).2.congr'
  filter_upwards with n
  simp [grid,ht.ne']

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
