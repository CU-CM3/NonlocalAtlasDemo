module

public import NonLocalLib.Application.E6JetsResults
public import NonLocalLib.Application.E5PhysicalResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Identification of the order-one half-space gradients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Companion
open E5Physical E5Harmonic Spectral Module E6TimePairing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b τ : ℝ} {p : powers E} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder} {Φ : ℝ × (E × ℝ) → ℝ}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

omit [Nontrivial E] in
theorem component {w : ℝ → ℝ} {v : E → ℝ} (h : MemLp (Layer.weightedPart 1 w) 2 vertical)
    (k : MemLp w 2 vertical) (q : MemLp v 2 volume) :
    part h q = part k q := by
  apply Lp.ext
  refine (Jets.part_rep h q).trans (EventuallyEq.trans ?_ (Jets.part_rep k q).symm)
  refine Eventually.of_forall fun z => ?_
  simp only [factor,Layer.weightedPart,Column.weight,sub_self,rpow_zero,sqrt_one,one_mul]

omit [Nontrivial E] in
theorem same_field (z : Atom E) :
    Layer.gradient oneOrder z.1 z.2 = E5Physical.gradient z.1 z.2 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact component
      (Layer.weighted_mem oneOrder (z.1.smooth.continuous_deriv le_rfl) z.1.compact.deriv)
      ((z.1.smooth.continuous_deriv le_rfl).memLp_of_hasCompactSupport z.1.compact.deriv)
      (z.2.property.1.continuous.memLp_of_hasCompactSupport z.2.property.2)
  apply WithLp.ofLp_injective 2
  exact funext fun i => component (Layer.weighted_mem oneOrder z.1.smooth.continuous z.1.compact)
    (z.1.smooth.continuous.memLp_of_hasCompactSupport z.1.compact) (axis_mem z.2 i)

variable (E)

omit [Nontrivial E] in
theorem same_sum : Layer.realSum E oneOrder = realSum E := by
  unfold Layer.realSum realSum
  exact congrArg (Finsupp.linearCombination ℝ) (funext same_field)

def lift : Sobolev E oneOrder →L[ℝ] Dir E :=
  (restore E).comp (ContinuousLinearMap.inl ℝ _ _)

variable {E}

theorem lift_values (G : Sobolev E oneOrder) :
    trace E (lift E G) = G ∧ residual E (lift E G) = 0 :=
  Prod.mk.inj (restored (lift_mem G))

theorem lifted_pair (G : Sobolev E oneOrder) (Z : Dir E) :
    ⟪lift E G,Z⟫ = ⟪G,trace E Z⟫ := by
  have he : ⟪lift E G,Z⟫ = ⟪trace E (lift E G),trace E Z⟫ +
      ⟪residual E (lift E G),residual E Z⟫ := (coordinates_inner _ _).symm
  rw [he,(lift_values G).1,(lift_values G).2,inner_zero_left,add_zero]

#print axioms same_sum
#print axioms lifted_pair

end Companion

end NonLocalLib.Application.E6Continue
