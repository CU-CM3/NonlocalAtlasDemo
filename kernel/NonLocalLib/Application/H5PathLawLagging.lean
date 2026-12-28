module

public import NonLocalLib.Application.H5PathNaturalData
public import NonLocalLib.Application.H5PathAgeOperator
public import NonLocalLib.Application.H5PathCompleteLag
public import NonLocalLib.Application.H5PathCompensation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The lagging process under the canonical laws

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709–1710 and 1717–1721.
DOI 10.1214/13-AOP905.
The strict pre-passage field includes the full completion under
its starting law. Normalization is stated on the exact support of
the conditional law and almost surely at the observed age.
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

variable {K : JumpLaw X} {du : Measure ℝ≥0}

-- claim: H5-t3-2@1
/-- Theorem 3.2 from nonnegative predictable compensation and deterministic Feller laws, with an explicit normalization criterion and almost sure support. -/
theorem lagging32 [SFinite du] (hc : Canonical A L) (hl : Measurable L) (hm : Marks K)
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z → LevySystem (L z) du K Z)
    (hz : z.2 ≤ s) (hst : s ≤ t)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ y, |Function.uncurry f y| ≤ C) :
    (Measurable (fun y : X × ℝ≥0 => advance K L s t f y.1 y.2) ∧
      ∀ y : X × ℝ≥0, |advance K L s t f y.1 y.2| ≤ C) ∧
    (∀ a, a ≤ s → ∀ x v, 0 ≤ v → advance K L a s (advance K L s t f) x v =
      advance K L a t f x v) ∧
    (∀ x v, 0 ≤ v → (advance K L s t (fun _ _ => 1) x v = 1 ↔
      v = 0 ∨ 0 < K (x,s-v) (tail v))) ∧
    (∀ᵐ p ∂L z, (pair true s p).2 = 0 ∨ 0 < K (tip true s p) (tail (pair true s p).2)) ∧
    (L z).completion[lags true t f ∘ rawMap (L z) | completeEarly (L z) (filtration L z) s]
      =ᵐ[(L z).completion] (fun q => Function.uncurry (advance K L s t f)
        (pair true s (rawMap (L z) q))) := by
  have hs : ∀ z, RawJumps (filtration L z) (L z) du K := by
    intro z Z hZ
    have := (hc.laws z).prob
    exact (hj z Z hZ).compensates
  have h : JumpStarts L (filtration L) du K := ⟨hc.stopped_data hl,hm,hs⟩
  exact ⟨hc.age_operator hl hm hst hf hb,fun _ ha x _ hv => h.compose hc ha hst hf hb x hv,
    fun x _ hv => h.ones hc hst x hv,h.support hc hz,h.completed hc hz hst hf hb⟩

#print axioms lagging32

end NonLocalLib.Application.H5Path
