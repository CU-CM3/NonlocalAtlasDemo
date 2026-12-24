module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Reinserting residual time and age into renewal transitions

H5, Meerschaert and Straka, *Ann. Probab.* 42 (2014), pp. 1707–1708
and 1711, Theorem 4.1, equations (4.1) and (4.2), DOI 10.1214/13-AOP905.
https://doi.org/10.1214/13-AOP905
The indexed journal pages were read without rehashing the archived file.

We check the operator algebra once the transition started from age or
residual zero is given. Positive ages use an unnormalised joint jump
measure, possibly infinite near zero. Its tail at each positive age
must be finite. The measure may have atoms, including at a test time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*}

abbrev Payoff (X : Type*) := X → ℝ → ℝ
abbrev Origin (X : Type*) := ℝ → Payoff X → X → ℝ

/-- The leading process counts down. Equality causes an immediate restart. -/
def leading (O : Origin X) (s : ℝ) (f : Payoff X) (x : X) (r : ℝ) : ℝ :=
  if s < r then f x (r - s) else O (s - r) f x

theorem leading_compose (O : Origin X) (f : Payoff X) {s t : ℝ}
    (ht : 0 ≤ t)
    (ho : ∀ u ≥ 0, ∀ x, O u (leading O t f) x = O (u+t) f x)
    (x : X) (r : ℝ) :
    leading O s (leading O t f) x r = leading O (s+t) f x r := by
  by_cases h : s < r
  · rw [leading, ite_eq_left h]
    by_cases k : s+t < r
    · rw [leading, ite_eq_left (show t < r-s by linarith), leading, ite_eq_left k,
        sub_sub]
    · rw [leading, ite_eq_right (show ¬ t < r-s by linarith), leading, ite_eq_right k,
        show t-(r-s) = s+t-r by linarith]
  · rw [leading, ite_eq_right h, ho _ (sub_nonneg.mpr (le_of_not_gt h)), leading,
      ite_eq_right (show ¬ s+t < r by linarith)]
    rw [show s-r+t = s+t-r by linarith]

variable [MeasurableSpace X] [Add X]

def tail (v : ℝ) : Set (X × ℝ) := {q | v ≤ q.2}

omit [Add X] in
theorem tail_measurable (v : ℝ) : MeasurableSet (tail v : Set (X × ℝ)) :=
  measurableSet_le measurable_const measurable_snd

/-- At equality w = u the lagging process is still at the pre-jump point. -/
def reward (O : Origin X) (f : Payoff X) (x : X) (u : ℝ) (q : X × ℝ) : ℝ :=
  if q.2 < u then O (u - q.2) f (x + q.1) else f x u

def lagging (K : X → Measure (X × ℝ)) (O : Origin X)
    (s : ℝ) (f : Payoff X) (x : X) (v : ℝ) : ℝ :=
  if v = 0 then O s f x else
    (∫ q in tail v, reward O f x (v+s) q ∂K x) / (K x).real (tail v)

variable {K : X → Measure (X × ℝ)} {O : Origin X} {f : Payoff X}
  {x : X} {s t u v C : ℝ}

theorem reward_integrable [MeasurableAdd₂ X]
    (hm : Measurable (fun p : X × ℝ => O p.2 f p.1))
    (hb : ∀ r ≥ 0, ∀ y, |O r f y| ≤ C)
    (hk : K x (tail v) ≠ ∞) (u : ℝ) :
    IntegrableOn (reward O f x u) (tail v) (K x) := by
  have hj : Measurable (reward O f x u) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      (hm.comp ((measurable_const.add measurable_fst).prodMk
        (measurable_const.sub measurable_snd))) measurable_const
  refine (integrableOn_const (C := max C |f x u|) hk).mono' hj.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, reward]
  split
  · next h => exact (hb _ (sub_nonneg.mpr h.le) _).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Restore the mass before splitting the integral. This identity also
covers an inaccessible age of zero tail mass. -/
theorem mass_mul_lagging (hv : 0 < v) (hk : K x (tail v) ≠ ∞) :
    (K x).real (tail v) * lagging K O t f x v =
      ∫ q in tail v, reward O f x (v+t) q ∂K x := by
  rw [lagging, ite_eq_right hv.ne']
  by_cases h : (K x).real (tail v) = 0
  · rw [h, zero_mul, Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff hk).mp h),
      integral_zero_measure]
  · exact mul_div_cancel₀ _ h

/-- Split on the half-open interval [v,v+s) and the weak survival
threshold [v+s,∞). Dividing by the mass of [v,∞) conditions the kernel. -/
theorem lagging_formula (hv : 0 < v) (hs : 0 ≤ s)
    (hi : IntegrableOn (reward O f x (v+s)) (tail v) (K x)) :
    lagging K O s f x v =
      ((∫ q in tail v \ tail (v+s), O (v+s-q.2) f (x+q.1) ∂K x) +
        (K x).real (tail (v+s)) * f x (v+s)) / (K x).real (tail v) := by
  have hsub : (tail (v+s) : Set (X × ℝ)) ⊆ tail v :=
    fun _ h => (le_add_of_nonneg_right hs).trans h
  have he : EqOn (reward O f x (v+s)) (fun q => O (v+s-q.2) f (x+q.1))
      (tail v \ tail (v+s)) :=
    fun _ h => ite_eq_left (lt_of_not_ge h.2)
  have hl : EqOn (reward O f x (v+s)) (fun _ => f x (v+s)) (tail (v+s)) :=
    fun _ h => ite_eq_right (not_lt.mpr h)
  rw [lagging, ite_eq_right hv.ne',
    ← setIntegral_congr_fun ((tail_measurable v).diff (tail_measurable (v+s))) he,
    setIntegral_sdiff (tail_measurable _) hi hsub,
    setIntegral_congr_fun (tail_measurable _) hl, setIntegral_const,
    smul_eq_mul, sub_add_cancel]

/-- The age composition law follows from the restart law at age zero.
No continuity or absence of atoms is imposed on the waiting-time law. -/
theorem lagging_compose (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hk : K x (tail (v+s)) ≠ ∞)
    (hi : IntegrableOn (reward O f x (v+(s+t))) (tail v) (K x))
    (ho : ∀ u ≥ 0, ∀ y, O u (lagging K O t f) y = O (u+t) f y) :
    lagging K O s (lagging K O t f) x v = lagging K O (s+t) f x v := by
  rcases hv.eq_or_lt with h | h
  · rw [← h, lagging, ite_eq_left rfl, lagging, ite_eq_left rfl, ho _ hs]
  let early : Set (X × ℝ) := tail v \ tail (v+s)
  have hsub : (tail (v+s) : Set (X × ℝ)) ⊆ tail v :=
    fun _ q => (le_add_of_nonneg_right hs).trans q
  have hu : early ∪ tail (v+s) = tail v := sdiff_union_of_subset hsub
  have hm : MeasurableSet early := (tail_measurable v).diff (tail_measurable _)
  have he : EqOn (reward O (lagging K O t f) x (v+s))
      (reward O f x (v+(s+t))) early := by
    intro q hq
    have hq' : q.2 < v+s := lt_of_not_ge hq.2
    rw [reward, ite_eq_left hq', ho _ (sub_nonneg.mpr hq'.le), reward,
      ite_eq_left (show q.2 < v+(s+t) by linarith),
      show v+s-q.2+t = v+(s+t)-q.2 by linarith]
  have hl : EqOn (reward O (lagging K O t f) x (v+s))
      (fun _ => lagging K O t f x (v+s)) (tail (v+s)) :=
    fun _ q => ite_eq_right (not_lt.mpr q)
  have hearly := (hi.mono_set (show early ⊆ tail v from sdiff_subset)).congr_fun he.symm hm
  have hlate := (integrableOn_const (C := lagging K O t f x (v+s)) hk).congr_fun
    hl.symm (tail_measurable _)
  have hsplit := setIntegral_union (show Disjoint early (tail (v+s)) from disjoint_sdiff_left)
    (tail_measurable _) hearly hlate
  rw [hu, setIntegral_congr_fun hm he, setIntegral_congr_fun (tail_measurable _) hl,
    setIntegral_const, smul_eq_mul, mass_mul_lagging (add_pos_of_pos_of_nonneg h hs) hk,
    add_assoc v s t] at hsplit
  rw [lagging, ite_eq_right h.ne', hsplit, lagging, ite_eq_right h.ne']
  unfold early
  rw [setIntegral_sdiff (tail_measurable _) hi hsub, sub_add_cancel]

/-- The age kernel preserves constants on supported states. If the
conditioning tail vanishes there is no conditional probability there. -/
theorem supported_preserves_one (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hk : 0 < v → (K x).real (tail v) ≠ 0)
    (ho : ∀ u ≥ 0, ∀ y, O u (fun _ _ => 1) y = 1) :
    lagging K O s (fun _ _ => 1) x v = 1 := by
  rcases hv.eq_or_lt with h | h
  · rw [← h, lagging, ite_eq_left rfl, ho _ hs]
  have he : reward O (fun _ _ => 1) x (v+s) = fun _ => 1 := by
    funext q
    rw [reward]
    split
    · next hq => exact ho _ (sub_nonneg.mpr hq.le) _
    · rfl
  rw [lagging, ite_eq_right h.ne', he, setIntegral_const, smul_eq_mul, mul_one,
    div_self (hk h)]

-- claim: H5-t4-1@1
/-- Operator model of (4.1) and (4.2). For each transition assume the
composition identity only from age or residual zero. It extends to every
nonnegative age and residual, with arbitrary joint jumps, a measurable
bounded lagging restart expectation and finite tails at positive ages.
The lagging formula keeps atoms at exact threshold in the survival term.
The Markov additive process and its restart law are not constructed.
The indexed journal pages were read without a new file hash. -/
theorem augmented_composition [MeasurableAdd₂ X] (A : Origin X)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hk : ∀ y r, 0 < r → K y (tail r) ≠ ∞)
    (hm : Measurable (fun p : X × ℝ => O p.2 f p.1))
    (hb : ∀ u ≥ 0, ∀ y, |O u f y| ≤ C)
    (ha : ∀ u ≥ 0, ∀ y, A u (leading A t f) y = A (u+t) f y)
    (ho : ∀ u ≥ 0, ∀ y, O u (lagging K O t f) y = O (u+t) f y) :
    (∀ y r, 0 ≤ r → leading A s (leading A t f) y r = leading A (s+t) f y r) ∧
    (∀ y v, 0 ≤ v → lagging K O s (lagging K O t f) y v = lagging K O (s+t) f y v) := by
  refine ⟨fun y r _ => leading_compose A f ht ha y r, ?_⟩
  intro y a h
  rcases h.eq_or_lt with h | h
  · rw [← h, lagging, ite_eq_left rfl, lagging, ite_eq_left rfl, ho _ hs]
  exact lagging_compose hs ht h.le (hk _ _ (add_pos_of_pos_of_nonneg h hs))
    (reward_integrable hm hb (hk y a h) _) ho

#print axioms lagging_formula
#print axioms supported_preserves_one
#print axioms augmented_composition

end NonLocalLib.Application.H5
