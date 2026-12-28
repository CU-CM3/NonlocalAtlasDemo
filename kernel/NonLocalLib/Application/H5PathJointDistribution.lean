module

public import NonLocalLib.Application.H5PathCrossingLaw
public import NonLocalLib.Application.H5PathCompensation
public import NonLocalLib.Application.H5PathNaturalData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Joint distributions and the initial atom

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1704–1708.
DOI 10.1214/13-AOP905.
The continuous crossing density of Proposition 2.2 is an independent
input. Proposition 2.1 is derived using the compensator of the raw
jumps. No jump-crossing or joint-distribution identity is assumed.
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
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.at_origin (h : Canonical A L) (x : X) (s : ℝ) :
    ∀ᵐ p ∂L (x,s), joint s p = (x,x,0,0) := by
  filter_upwards [h.regular (x,s),(h.laws (x,s)).initial] with p hp hz
  rw [hp.initial (congrArg Prod.snd hz),hz]

-- claim: H5-t2-3@1
/-- Joint law for t > s and the initial atom at t = s. Assume the
single-time continuous crossing identity of Proposition 2.2 and the
nonnegative jump-compensator rule (2.11). Absolute integrability and
quasi-left continuity are derived here.
The occupation measure is the pushforward of operational time. -/
theorem distribution23 [SFinite du] [NullSingletonClass du] (h : Canonical A L)
    (hmL : Measurable L)
    (x : X) (hst : s < t)
    (hK : Marks K) (hl : LevySystem (L (x,s)) du K univ)
    (dx : Measure X) (γ u : X → ℝ)
    (hd : ∀ g : X → ℝ, Measurable g → (∀ y, |g y| ≤ C) →
      (∫ p in exactHit t, g (tip true t p).1 ∂L (x,s)) =
      ∫ y, g y * γ y * u y ∂dx)
    {j : Joint X → ℝ} (hj : Measurable j) (hb : ∀ z, |j z| ≤ C) :
    (∀ᵐ p ∂L (x,s), joint s p = (x,x,0,0)) ∧
    (∫ p, j (joint t p) ∂L (x,s)) =
      (∫ y, j (y,y,0,0) * γ y * u y ∂dx) +
      (∫ z in {z | z.2 ∈ Icc s t},
        ∫ q in tail (t-z.2), j (z.1,z.1+q.1,t-z.2,q.2-(t-z.2)) ∂K z
        ∂occupation (L (x,s)) du) := by
  have h₀ := h.data hmL
  have := (h.laws (x,s)).prob
  refine ⟨h.at_origin _ _,?_⟩
  have hr : ∀ᵐ p ∂L (x,s), Regular p ∧ (p 0).2 = s :=
    (h.regular _).and ((h.laws _).initial.mono fun _ hp => congrArg Prod.snd hp)
  have hm : Measurable (fun y => j (y,y,0,0)) :=
    hj.comp (measurable_id.prodMk (measurable_id.prodMk measurable_const))
  exact (law_joint hr hst.le (h₀.raw.quasi _) (h₀.usual _) (h₀.adapted _) hK
    hl.summable hl.compensates hj hb).trans
    (congrArg (fun v => v + ∫ z in {z | z.2 ∈ Icc s t},
      sumAt K t (jumpTerm t j) z ∂occupation (L (x,s)) du)
      (hd _ hm fun y => hb (y,y,0,0)))

#print axioms distribution23

end NonLocalLib.Application.H5Path
