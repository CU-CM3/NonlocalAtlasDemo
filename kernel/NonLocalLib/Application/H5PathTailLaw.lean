module

public import NonLocalLib.Application.H5PathRestarts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Ring
/-!
# H5 · Conditioning on a positive age, including atoms

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709–1711.
DOI 10.1214/13-AOP905.
Normalize the joint space–time jump law on the weak tail (3.2).
Payoffs on the equality boundary remain in the survival term.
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

def atAge (M : Measure (X × ℝ)) (v : ℝ) : Measure (X × ℝ) :=
  if v = 0 then Measure.dirac (0,0) else (M (tail v))⁻¹ • M.restrict (tail v)

variable {M : Measure (X × ℝ)}

omit [ProperSpace X] [BorelSpace X] in
theorem atAge_apply (hv : v ≠ 0) {D : Set (X × ℝ)} (hd : MeasurableSet D) :
    atAge M v D = (M (tail v))⁻¹ * M (D ∩ tail v) := by
  rw [atAge,ite_eq_right hv,smul_apply,Measure.restrict_apply hd]
  rfl

omit [ProperSpace X] [BorelSpace X] in
theorem atAge_total (hv : v ≠ 0) (hm : M (tail v) ≠ ∞) :
    atAge M v univ = if M (tail v) = 0 then 0 else 1 := by
  rw [atAge_apply hv MeasurableSet.univ,univ_inter]
  split
  · next h => rw [h,mul_zero]
  · next h => exact ENNReal.inv_mul_cancel h hm

omit [ProperSpace X] [BorelSpace X] in
theorem atAge_survival (hv : v ≠ 0) (ht : v ≤ t) :
    (atAge M v).real (tail t) = (M.real (tail v))⁻¹ * M.real (tail t) := by
  have hs : (tail t : Set (X × ℝ)) ⊆ tail v := fun _ h => ht.trans h
  rw [measureReal_def,atAge_apply hv (tail_measurable _),inter_eq_self_of_subset_left hs,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  rfl

omit [ProperSpace X] [BorelSpace X] in
theorem atAge_early (hv : v ≠ 0) (g : X × ℝ → ℝ) (t : ℝ) :
    (∫ q in tail v \ tail t, g q ∂atAge M v) =
      (M.real (tail v))⁻¹ * ∫ q in tail v \ tail t, g q ∂M := by
  rw [atAge,ite_eq_right hv,Measure.restrict_smul,
    Measure.restrict_restrict ((tail_measurable _).diff (tail_measurable _)),
    inter_eq_self_of_subset_left sdiff_subset,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul]
  rfl

omit [ProperSpace X] [BorelSpace X] in
theorem conditioned_formula {K : X → Measure (X × ℝ)} {O : Origin X}
    (hv : 0 < v) (ht : 0 ≤ t)
    (hi : IntegrableOn (reward O f x (v+t)) (tail v) (K x)) :
    lagging K O t f x v =
      f x (v+t) * (atAge (K x) v).real (tail (v+t)) +
      ∫ q in tail v \ tail (v+t), O (v+t-q.2) f (x+q.1) ∂atAge (K x) v := by
  rw [lagging_formula hv ht hi,atAge_early hv.ne',
    atAge_survival hv.ne' (le_add_of_nonneg_right ht),div_eq_mul_inv]
  ring

#print axioms conditioned_formula

end NonLocalLib.Application.H5Path
