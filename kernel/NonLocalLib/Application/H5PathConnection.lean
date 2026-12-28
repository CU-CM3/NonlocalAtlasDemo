module

public import NonLocalLib.Application.H5PathGraphCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · From the coefficient formula to both transition operators

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1703 and 1710–1711.
DOI 10.1214/13-AOP905.
The kernel in the transition law is the same measure appearing in
(2.5). Condition (2.6) gives all positive tail bounds. The graph-core
hypothesis specifies the domain requirement used in this argument.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal


open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem wait_tail (M : Measure (X × ℝ))
    (hi : Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) M)
    (r : ℝ) (hr : 0 < r) : M (tail r) ≠ ∞ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) (hi.measure_ge_lt_top (lt_min zero_lt_one hr))
  intro q hq
  have he : r ≤ q.2 := hq
  exact min_le_min le_rfl ((he.trans (le_abs_self _)).trans
    (le_add_of_nonneg_left (sq_nonneg _)))

theorem GraphCore.transitions (hA : GraphCore A F D)
    (h : Canonical A L) (hm : Measurable L)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hst : s ≤ t) (x : X) :
    (L (x,s)).map (fun p => (pair true t p,pair false t p)) =
      (L (x,0)).map (fun p => (pair true (t-s) p,pair false (t-s) p)) ∧
    (∀ r, 0 ≤ r → residual (start L false) s t f x r =
      if t-s < r then f x (r-(t-s)) else fresh L false (t-s-r) f x) ∧
    age (fun y _ => F.K y) (start L true) s t f x 0 = fresh L true (t-s) f x ∧
    (∀ v, 0 < v → age (fun y _ => F.K y) (start L true) s t f x v =
      f x (v+(t-s)) * (atAge (F.K x) v).real (tail (v+(t-s))) +
      ∫ q in tail v \ tail (v+(t-s)),
        fresh L true (v+(t-s)-q.2) f (x+q.1) ∂atAge (F.K x) v) :=
  theorem41 h hm hA.additive F.K (fun y => wait_tail _ (hi y)) hf hb hst x

#print axioms GraphCore.transitions

end NonLocalLib.Application.H5Path
