module

public import NonLocalLib.Application.H3FifthCadlag

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · No spatial jump on any flat interval of the inverse clock
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock Function
namespace Change
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {U : W → ℝ → ℝ}


theorem random_time (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t))
    (h₀ : ∀ᵐ ω ∂P, A ω 0 = 0) (hs : Stationary P A)
    {X : W → ℝ} (hx : Measurable X) (hx' : ∀ w, 0 < X w) :
    ∀ᵐ p ∂P.prod Q, leftLim (A p.1) (X p.2) = A p.1 (X p.2) := by
  let p (ω : Ω) (w : W) := leftLim (A ω) (X w) = A ω (X w)
  have hg : Measurable (fun p : Ω × W => (p.1,X p.2)) :=
    measurable_fst.prodMk (hx.comp measurable_snd)
  have hp : MeasurableSet {z : Ω × W | p z.1 z.2} :=
    measurableSet_eq_fun ((joint_left ha hm).comp hg) ((joint ha hm).comp hg)
  apply (Measure.ae_prod_iff_ae_ae hp).mpr
  apply (Measure.ae_ae_comm (p := p) hp).mpr
  exact Eventually.of_forall fun w => no_fixed ha hm h₀ hs (hx' w)

/-- Constancy on a nontrivial interval forces the spatial trajectory to
agree with its left limit at this operational time. -/
def Compatible (a : ℝ → E) (D : ℝ → ℝ) :=
  ∀ s t, 0 ≤ s → s < t → inverse D s = inverse D t →
    leftLim a (inverse D t) = a (inverse D t)

-- claim: H3-t4-2@1
/-- Journal p. 632. Independent paths represented on the product law
satisfy the no-flat-interval-at-a-spatial-jump condition. The proof uses
stationary increments to rule out fixed jumps and a countable rational
test for all nontrivial flat intervals at once. -/
theorem compatible (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t))
    (h₀ : ∀ᵐ ω ∂P, A ω 0 = 0) (hs : Stationary P A)
    (hp : ∀ w, Path (U w)) (hu : ∀ t ≥ 0, Measurable (fun w => U w t)) :
    ∀ᵐ p ∂P.prod Q, Compatible (A p.1) (U p.2) := by
  have hq : ∀ᵐ p ∂P.prod Q, ∀ q : ℚ, 0 < (q:ℝ) →
      leftLim (A p.1) (inverse (U p.2) q) = A p.1 (inverse (U p.2) q) := by
    apply ae_all_iff.mpr
    intro q
    by_cases h : 0 < (q:ℝ)
    · filter_upwards [random_time (Q := Q) ha hm h₀ hs (NonLocalLib.Kernel.RandomTime.inverse_measurable hp hu (q:ℝ))
        (fun w => (hp w).inverse_pos h)] with p he
      exact fun _ => he
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hq] with p h
  intro s t hs' hst he
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hst
  have hr := h q (hs'.trans_lt h₁)
  have hmono := (hp p.2).inverse_monotone
  have he' : inverse (U p.2) q = inverse (U p.2) t :=
    (hmono h₂.le).antisymm (he.ge.trans (hmono h₁.le))
  rw [he'] at hr
  exact hr

#print axioms compatible

end Change

end NonLocalLib.Application.H3Fifth
