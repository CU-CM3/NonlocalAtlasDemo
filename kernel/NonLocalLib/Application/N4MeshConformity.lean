module

public import NonLocalLib.Application.N4MeshDiscrete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N4 · Admissible polynomial degrees for the zero-exterior fractional energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]


open E5Tests

/-- At the upper orders the distance to any conforming piecewise constant
function is at least the L² size of the target. -/
theorem obstruction (hb : Bornology.IsBounded Ω) (hs : 1/2 ≤ s)
    (M : Grid Ω R h) (hp : M.P0 v) (hv : Solution μ s Ω v) (u : E → ℝ) :
    (∫ x, u x ^ 2 ∂μ) ≤ size μ s (u-v) := by
  have he := M.step_rigidity hb hs hp hv.meas hv.diff.integrable_sq
  have h : (∫ x, u x ^ 2 ∂μ) = ∫ x, ((u-v) x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply,hx,Pi.zero_apply,sub_zero]
  unfold size
  rw [h]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

-- claim: N4-result-5@1
/-- Discussion after (15), printed p. 1374. The completion is the one defined
on p. 1368. Grid data include the shape constant and compatible affine nodal
coordinates. Density holds on every sufficiently fine such grid, including
nonuniform refinements. A two-sided value gap in an interior neighbourhood
forces infinite energy at and above the threshold. For P0 the obstruction
also holds globally, including jumps across the exterior boundary. -/
theorem conformity (μ : Measure E) [μ.IsAddHaarMeasure]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : 0 < R)
    (hs : 0 < s) (hl : s < 1) :
    Dense μ s Ω R (fun M => M.P1) ∧
    (s < 1/2 → Dense μ s Ω R (fun M => M.P0)) ∧
    (1/2 ≤ s →
      (∀ u, Measurable u → InteriorJump μ Ω u →
        ∫⁻ q, ENNReal.ofReal (inc u q ^ 2) ∂pairs μ s = ⊤) ∧
      (∀ {h : ℝ} (M : Grid Ω R h) v, M.P0 v → Solution μ s Ω v →
        v =ᵐ[μ] 0 ∧ ∀ u, (∫ x, u x ^ 2 ∂μ) ≤ size μ s (u-v))) := by
  have hm : μ Ω ≠ ⊤ := hb.measure_lt_top.ne
  refine ⟨linear ho hm hR.le hs hl,constants ho hm hR.le hs,fun hh =>
    ⟨fun _ hu hj => jump_infinite hh hu hj,?_⟩⟩
  intro h M v hp hv
  exact ⟨M.step_rigidity hb hh hp hv.meas hv.diff.integrable_sq,obstruction hb hh M hp hv⟩

#print axioms conformity

end NonLocalLib.Application.N4.Conforming
