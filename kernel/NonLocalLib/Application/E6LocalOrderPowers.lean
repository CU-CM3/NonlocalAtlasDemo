module

public import NonLocalLib.Application.E6LocalOrderStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed time steps, iteration and contractivity of the local step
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

theorem Approach.fixed (a : Approach m h M S H R) (hr : 0 < r) :
    Approach m r M S (fun _ => r) R :=
  ⟨a.power,fun n => { a.term n with length := hr },a.exponents,a.orders,tendsto_const_nhds⟩

theorem Approach.iterates (a : Approach m h M S H R) (hr : 0 < r)
    (u : bounded (volume : Measure E)) (i : ℕ) :
    Tendsto (fun n => ((R n r)^[i] u).val) atTop (𝓝 ((localJ m r)^[i] u).val) := by
  induction i with
  | zero => exact tendsto_const_nhds
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    apply E6EulerContinuity.near ((a.fixed hr).resolvents ((localJ m r)^[i] u))
    rw [tendsto_iff_dist_tendsto_zero] at ih
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => E6EulerConvergence.close (a.term n).power (a.term n).stationary hr
        ((R n r)^[i] u) ((localJ m r)^[i] u) 1) ih

theorem Approach.lip (a : Approach m h M S H R) (hr : 0 < r) :
    LipschitzWith 1 (fun f : bounded (volume : Measure E) => (localJ m r f).val) := by
  apply LipschitzWith.of_dist_le_mul
  intro u y
  rw [NNReal.coe_one,one_mul,Subtype.dist_eq]
  apply le_of_tendsto (((a.fixed hr).resolvents u).dist ((a.fixed hr).resolvents y))
  filter_upwards with n
  exact E6EulerConvergence.close (a.term n).power (a.term n).stationary hr u y 1

theorem Approach.agree (a : Approach m h M S H R) (hr : 0 < r)
    (u : bounded (volume : Measure E)) (n : ℕ) :
    (E6Mild.step (localJ m) r)^[n] u.val = ((localJ m r)^[n] u).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact (bounded_dense volume).extend_eq (a.lip hr).continuous _

theorem Approach.under_zero (a : Approach m 0 M S H R)
    (u : bounded (volume : Measure E)) : (localJ m 0 u).val = u.val := by
  have hs : LocalStep m 0 u.val u.val := by
    refine ⟨L1.integrable_coeFn _,(Lp.stronglyMeasurable _).measurable,
      E6StepMoment.bound u,fun _ _ _ => ?_⟩
    rw [sub_self, zero_mul]
  exact Lp.ext ((a.stationary u).unique hs a.power le_rfl)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
