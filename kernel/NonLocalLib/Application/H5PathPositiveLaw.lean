module

public import NonLocalLib.Application.H5PathPositiveOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Composition on nonnegative residual states

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Every restart sees only nonnegative residuals. Hence restricting the intermediate function to the state space preserves both branches of the composition law.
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

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {J : X × ℝ → Flow X}

variable {g : X × ℝ≥0 → ℝ}

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.restrict_payoff (h : Canonical A L) (a s : ℝ) (f : Payoff X)
    (y : X × ℝ≥0) :
    transition L a s (fun z => f z.1 z.2) y =
      H5RoundTwo.residual (start L false) a s f y.1 y.2 := by
  rw [transition_formula,H5RoundTwo.residual]
  split
  · next ht =>
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)]
  apply integral_congr_ae
  filter_upwards [h.regular (y.1,a+y.2)] with p hp
  change f (leading s p).1 (leading s p).2 = f (pair false s p).1 (pair false s p).2
  rw [hp.leading_snd]
  rfl

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.transition_one (h : Canonical A L) (s t : ℝ) (y : X × ℝ≥0) :
    transition L s t (fun _ => 1) y = 1 := by
  rw [transition_formula]
  split
  · rfl
  have := (h.laws (y.1,s+y.2)).prob
  simp

theorem FellerData.transition_comp (h : FellerData A L J)
    (ha : a ≤ s) (hst : s ≤ t) (hg : Measurable g) (hb : ∀ y, |g y| ≤ C)
    (y : X × ℝ≥0) :
    transition L a s (transition L s t g) y = transition L a t g y := by
  exact (h.canonical.restrict_payoff a s
    (H5RoundTwo.residual (start L false) s t (onResidual g)) y).trans
    (h.raw.residual h.canonical (onResidual_meas hg) (onResidual_bound hb) ha hst y.1
      y.2.val_nonneg).2

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.transition_now (h : Canonical A L)
    (g : X × ℝ≥0 → ℝ) (s : ℝ) (y : X × ℝ≥0) :
    transition L s s g y = g y := by
  obtain ⟨x,r⟩ := y
  rw [transition_formula]
  by_cases hr : 0 < r
  · simp [sub_self,hr]
  have he : r = 0 := le_antisymm (le_of_not_gt hr) zero_le
  have := (h.laws (x,s)).prob
  simp only [he,sub_self,NNReal.coe_zero,lt_self_iff_false,ite_false,add_zero]
  have h₀ : ∀ᵐ p ∂L (x,s), leading s p = (x,0) := by
    filter_upwards [h.regular (x,s),(h.laws (x,s)).initial] with p hp hz
    have ht : (p 0).2 = s := congrArg Prod.snd hz
    simp [leading,stateOf,pair,hp.tip_zero _ ht.ge,hz]
  simpa using integral_congr_ae (μ:=L (x,s)) (f:=fun p => g (leading s p))
    (g:=fun _ => g (x,0)) (h₀.mono fun _ e => congrArg g e)

#print axioms FellerData.transition_comp
#print axioms Canonical.transition_now

end NonLocalLib.Application.H5Path
