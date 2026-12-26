module

public import NonLocalLib.Application.E6VariationStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Fixed grids and uniform error estimates

The time of observation and the total length of the comparison grid
may differ. This covers sequences of times tending to zero as well.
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

theorem Sequence.fixed (a : Sequence m σ h J M S H R) (hr : 0 < r) :
    Sequence m σ r J M S (fun _ => r) R :=
  ⟨{ a.limit with length := hr },fun n => { a.term n with length := hr },
    a.exponents,a.orders,tendsto_const_nhds⟩

theorem Sequence.iterates (a : Sequence m σ h J M S H R) (hr : 0 < r)
    (u : bounded (volume : Measure E)) (i : ℕ) :
    Tendsto (fun n => ((R n r)^[i] u).val) atTop (𝓝 ((J r)^[i] u).val) := by
  induction i with
  | zero => exact tendsto_const_nhds
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    apply E6EulerContinuity.near ((a.fixed hr).resolvents ((J r)^[i] u))
    rw [tendsto_iff_dist_tendsto_zero] at ih
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => E6EulerConvergence.close (a.term n).power (a.term n).stationary hr
        ((R n r)^[i] u) ((J r)^[i] u) 1) ih

theorem grid_square (hm : 0 < m) (hT : BoundedFlow (bond E σ) m J T) (hr : 0 < r)
    (ha : 0 < a) (u : bounded (volume : Measure E)) (i : ℕ) (t : ℝ≥0) :
    dist (T.run t (J r u)).val ((J a)^[i] (J r u)).val ^ 2 ≤
      (((t:ℝ) - i*a)^2 + (i*a)*a) * (dist (J r u).val u.val / r)^2 := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    have h₀ := E6EulerGrid.square hm hT.equation ha ha hr u 0 i
    rw [T.start]
    simpa only [Function.iterate_zero_apply,E6EulerGrid.variance,Nat.cast_zero,zero_mul,
      add_zero,NNReal.coe_zero] using h₀
  have hl := ((hT.limit (J r u) t ht).dist
    (tendsto_const_nhds (x := ((J a)^[i] (J r u)).val))).pow 2
  have hu : Tendsto (fun n => E6EulerGrid.variance (width t n) a t (i*a) *
      (dist (J r u).val u.val / r)^2) atTop
      (𝓝 ((((t:ℝ)-i*a)^2 + (i*a)*a) * (dist (J r u).val u.val / r)^2)) := by
    simpa only [mul_zero,add_zero,E6EulerGrid.variance] using
      ((((E6EulerGrid.width_zero t).const_mul (t:ℝ)).const_add (((t:ℝ)-i*a)^2)).add_const
        ((i*a)*a)).mul_const ((dist (J r u).val u.val / r)^2)
  apply le_of_tendsto_of_tendsto hl hu
  refine Eventually.of_forall fun n => ?_
  have h₀ := E6EulerGrid.square hm hT.equation (E6EulerGrid.width_pos ht n) ha hr u (n+1) i
  rwa [E6EulerGrid.exact_time] at h₀

def err (t τ : ℝ≥0) (a r D : ℝ) :=
  D + √((((t:ℝ)-τ)^2 + (τ:ℝ)*a) * (D/r)^2) + D

theorem grid_bound (hm : 0 < m) (hT : BoundedFlow (bond E σ) m J T) (hr : 0 < r)
    (ha : 0 < a) (u : bounded (volume : Measure E)) {i : ℕ} (he : i*a = (τ:ℝ)) (t : ℝ≥0) :
    dist (T.run t u).val ((J a)^[i] u).val ≤ err t τ a r (dist (J r u).val u.val) := by
  have h₀ := grid_square hm hT hr ha u i t
  rw [he] at h₀
  have hb := Real.le_sqrt_of_sq_le h₀
  apply (dist_triangle _ ((J a)^[i] (J r u)).val _).trans
  apply add_le_add _ (E6EulerConvergence.close hm hT.equation ha (J r u) u i)
  apply (dist_triangle _ (T.run t (J r u)).val _).trans
  have hc := (T.restricted t).dist_le_mul u (J r u)
  rw [NNReal.coe_one,one_mul,Subtype.dist_eq,dist_comm u.val] at hc
  exact add_le_add hc hb

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
