module

public import NonLocalLib.Application.H5PathReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The change from two-time kernels to elapsed-time kernels

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710–1711.
DOI 10.1214/13-AOP905.
Proof of the shift argument of Theorem 4.1. We take the generator
translation identity on its graph as input. The calculation derives the
semigroup commutation and the shift of both inverse-time evaluations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

-- claim: H5-t4-1@1
/-- Theorem 4.1, equations (4.1) and (4.2). From the generator graph
symmetry and a time-independent jump measure, derive the canonical
joint law under a clock shift and the elapsed-time formulas for
the two operators of Section 3. Equality at the lagging threshold
remains in the survival term. No augmented restart or composition
identity is assumed. Identification of the operators as conditional
transitions is the separate stochastic argument of Section 3. -/
theorem theorem41 (h : Canonical A L) (hm : Measurable L) (hA : Additive A)
    (K : X → Measure (X × ℝ)) (hk : ∀ y r, 0 < r → K y (tail r) ≠ ∞)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hst : s ≤ t) (x : X) :
    (L (x,s)).map (fun p => (pair true t p,pair false t p)) =
      (L (x,0)).map (fun p => (pair true (t-s) p,pair false (t-s) p)) ∧
    (∀ r, 0 ≤ r → residual (start L false) s t f x r =
      if t-s < r then f x (r-(t-s)) else fresh L false (t-s-r) f x) ∧
    age (fun y _ => K y) (start L true) s t f x 0 = fresh L true (t-s) f x ∧
    (∀ v, 0 < v → age (fun y _ => K y) (start L true) s t f x v =
      f x (v+(t-s)) * (atAge (K x) v).real (tail (v+(t-s))) +
      ∫ q in tail v \ tail (v+(t-s)),
        fresh L true (v+(t-s)-q.2) f (x+q.1) ∂atAge (K x) v) := by
  refine ⟨h.joint_law hA x s t,fun r _ => h.residual hA hf s t x r,?_,
    fun v hv => h.age_formula hA hm hf hb K hst hv (hk x v hv)⟩
  rw [h.lag hA hf,lagging,ite_eq_left rfl]

#print axioms theorem41

end NonLocalLib.Application.H5Path
