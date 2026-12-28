module

public import NonLocalLib.Application.H5PathCompensator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Crossing costs under the compensator

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1718–1719.
DOI 10.1214/13-AOP905.
The weak lower threshold is kept through the change of measure.
The conditional formula will also use predictable indicators other
than the whole event.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {p : Path X} {q : ℝ}

open Classical H5
variable {Z : Indicator X} {g : Probe X} {C : ℝ}
    {K : JumpLaw X} {du : Measure ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem spend_eq (Z : Indicator X) (K : JumpLaw X) (t : ℝ) (g : Probe X)
    (p : Path X) (u : ℝ≥0) :
    spend Z K (gated t g) p u =
      if (p,u) ∈ Z ∧ (sample true u p).2 < t then
        (∫ q in tail (t-(sample true u p).2),
          g (sample true u p,q) ∂K (sample true u p)) else 0 := by
  let z := sample true u p
  rw [spend]
  by_cases h : (p,u) ∈ Z
  · rw [ite_eq_left h]
    by_cases ht : z.2 < t
    · rw [ite_eq_left ⟨h,ht⟩,← integral_indicator (tail_measurable _)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro q
      have he : selected t z q ↔ q ∈ tail (t-z.2) := by
        simp only [selected,ht,true_and,tail,mem_ofPred_eq,sub_le_iff_le_add',z]
      change gated t g (z,q) = (tail (t-z.2)).indicator (fun r => g (z,r)) q
      rw [gated,indicator]
      exact if_congr he rfl rfl
    rw [ite_eq_right fun hh => ht hh.2]
    have hz : (fun q => gated t g (z,q)) = fun _ => 0 := by
      funext q
      rw [gated,ite_eq_right fun hs => ht hs.1]
    rw [show sample true u p = z from rfl,hz,integral_zero]
  rw [ite_eq_right h,ite_eq_right fun hh => h hh.1]

omit [ProperSpace X] [BorelSpace X] in
theorem Compensates.selected (h : Compensates P du K Z)
    (hp : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 ≤ t)
    (hm : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ p, if (p,epoch t p) ∈ Z ∧ (tip true t p).2 < t then
        g (tip true t p,increment (epoch t p) p) else 0 ∂P) =
      ∫ p, ∫ u, if (p,u) ∈ Z ∧ (sample true u p).2 < t then
        (∫ q in tail (t-(sample true u p).2),
          g (sample true u p,q) ∂K (sample true u p)) else 0 ∂du ∂P := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb (0,0))
  have he := h _ (gated_meas t hm) ⟨C,gated_bound t hc hb⟩
    (hp.mono fun p h₁ => ⟨epoch t p,fun _ => h₁.1.elsewhere _ _⟩)
  simp_rw [spend_eq] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [hp] with p h₁
  exact (h₁.1.jump_sum _ _ h₁.2).symm

#print axioms Compensates.selected

end NonLocalLib.Application.H5Path
