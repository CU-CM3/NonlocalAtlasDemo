module

public import NonLocalLib.Application.B7FlowForm
public import NonLocalLib.Application.B7FlowVariational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Well-posedness of the homogeneous parabolic Dirichlet problem

arXiv:1309.5028v2, pp. 21–23, Theorem 5.3. The squared graph norm adds
the squared L² norms of the state and the weighted increment.
Ek pairs the two orientations of (5.3) before integration. Inputs.integral
identifies it with the symmetric and skew contributions, Inputs.literal
with the ordinary integral whenever the latter exists. The proof uses no
spatial cancellation, Poincaré inequality or time continuity of the multiplier.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

-- claim: B7-t5-3@1
/-- Theorem 5.3. Fix the horizon. For every L² initial state extended by zero
and every square-integrable dual load there is a unique variational solution.
`Equation` tests (5.5) with every element of the zero-exterior graph. It includes
the strong initial trace. `Controlled` exhibits the time derivative in the dual
and bounds the W norm as in (5.7). The constant is uniform in both data. -/
theorem parabolic {T : ℝ} (ht : 0 < T) (hΩ : IsOpen Ω)
    (H : Inputs p r C D) (b : Coefficient E) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : X, (∀ᵐ z, z ∉ Ω → x z = 0) →
      ∀ f : Paths T (StrongDual ℝ (data Ω p r).space),
        ∃ u : Paths T (data Ω p r).space,
          Equation (data Ω p r).state (Ek b Ω p r) x f u ∧
          Controlled (data Ω p r).state x u (K*(‖f‖+‖x‖)) ∧
          ∀ v, Equation (data Ω p r).state (Ek b Ω p r) x f v → v = u := by
  let L := 1/4+2*(C*D)^2
  let M := 1/2+C*D
  have hM : 0 ≤ M := add_nonneg (by norm_num) (mul_nonneg H.c H.d)
  have hm : (0:ℝ) < 1/8 := by norm_num
  have hc := cost_pos T L hm
  refine ⟨1+(1+M)*cost T (1/8) L,by positivity,?_⟩
  intro x hx f
  exact variational ht (inject _) (H.dense hΩ x hx) (family b (H.comparison Ω)) hm
    (spatial_lower b (H.comparison Ω)) (H.exact_form b) f

#print axioms parabolic

end NonLocalLib.Application.B7.Flow
