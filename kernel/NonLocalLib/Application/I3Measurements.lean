module

public import NonLocalLib.Application.I3Schrodinger
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.I3.Sobolev

open NonLocalLib.Kernel

/-!
# I3 · Partial exterior measurements

Use the unique-continuation theorem only for homogeneous variations and
the open exterior test sets in Lemma 4.1. The two such sets may differ.
-/

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Sobolev μ ν E) {a b : Potential μ}

/-- The C∞ compactly supported tests in the exterior are zero in Ω.
The continuation clause is the instance of Theorem 1.2 on this open set,
written in distributional form via (-Δ)^(s/2) on both arguments. -/
structure Exterior (F : Submodule ℝ E) : Prop where
  vanishes : ∀ f : F, S.R f = 0
  continuation : ∀ u : S.W, (∀ f : F, ⟪S.D u,S.D f⟫ = 0) → u = 0

variable [CompleteSpace S.W]

/-- Lemma 2.4 on global representatives of exterior data. -/
def DN (h : S.Nonresonant a) (f g : E) : ℝ := S.B a (S.solution h f) g

theorem duality (h : S.Nonresonant a) (f g : E) :
    S.DN h f g = S.B a f (S.solution h g) := by
  have p := S.test h f _ (S.trace h g)
  have q := S.test h g _ (S.trace h f)
  rw [map_sub,sub_eq_zero] at p q
  rw [DN,← p,S.symmetric a (S.solution h f) (S.solution h g),q,S.symmetric]

theorem dense_tests {F : Submodule ℝ E} (x : S.Exterior F) (h : S.Nonresonant a) :
    DenseRange (fun f : F => S.R (S.solution h f)) := by
  refine runge S.W F S.R (S.B a) ((S.solution h).comp F.subtype) S.interior
    x.vanishes (fun f => S.trace h f) ?_ ?_ (S.shift a) (S.compact_shift a)
    (S.coercive a) (S.homogeneous a h)
  · intro f w hw
    rw [S.symmetric]
    exact S.test h f w hw
  intro u z
  apply x.continuation
  intro f
  have e := z f
  rw [S.form,x.vanishes,inner_zero_right,add_zero] at e
  exact e

-- claim: I3-t1-1@2
/-- Theorem 1.1, printed p. 466. Equality of partial Dirichlet-to-Neumann
measurements on independent exterior test sets identifies bounded real
potentials almost everywhere. The compact embedding, interior test density
and exterior unique continuation are the Sobolev inputs to Lemma 4.1.
No density of solutions or inverse of the Dirichlet operator is assumed. -/
theorem recover [IsFiniteMeasure μ] {F G : Submodule ℝ E}
    (left : S.Exterior F) (right : S.Exterior G)
    (p : S.Nonresonant a) (q : S.Nonresonant b)
    (measured : ∀ (f : F) (g : G), S.DN p f g = S.DN q f g) :
    a.q =ᵐ[μ] b.q := by
  apply a.identify b
  refine potentialRecovery S.W F G S.R ((S.solution p).comp F.subtype)
    ((S.solution q).comp G.subtype) (S.B a) (S.B b) (a.op - b.op)
    (constant μ) _ _ rfl ?_ (fun f => S.trace p f) (fun g => S.trace q g)
    (fun f => S.test p f) ?_ (S.dense_tests left p) (S.dense_tests right q) ?_
  · intro u v
    change S.B a u v - S.B b u v = ⟪a.op (S.R u)-b.op (S.R u),S.R v⟫
    rw [S.form,S.form,inner_sub_left,add_sub_add_left_eq_sub]
  · intro g w hw
    rw [S.symmetric]
    exact S.test q g w hw
  intro f g
  exact (measured f g).trans (S.duality q f g)

#print axioms recover

end NonLocalLib.Application.I3.Sobolev
end
