module

public import NonLocalLib.Application.H3FifthVectorShort

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The genuine walk stopped at the number of completed waits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

open NonLocalLib.Application.H3 (clockVector)
open NonLocalLib.Kernel.InverseClock

def stopped (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (q : ℝ → ℝ)
    (N : G → ℝ → ℕ) (z : I → ℝ) (c : ℝ) (p : Ω × G) (i : I) :=
  B (q c) (walk Y (N p.2 (c*z i)) p.1)

def changed (A : W → ℝ → E) (U : H → ℝ → ℝ) (z : I → ℝ) (p : W × H) (i : I) :=
  A p.1 (inverse (U p.2) (z i))

omit [Fintype I] [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem stopped_exact (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (q : ℝ → ℝ)
    (N : G → ℝ → ℕ) (z : I → ℝ) (hc : 0 < q c) :
    sample (vector (scaled B Y (q c))) (scaledCount q N z c) = stopped B Y q N z c := by
  funext p i
  have hn := div_nonneg (Nat.cast_nonneg (α := ℝ) (N p.2 (c*z i))) hc.le
  rw [sample,vector,scaled,scaledCount,max_eq_left hn,mul_div_cancel₀ _ hc.ne',Nat.floor_natCast]
  rfl

omit [Fintype I] [MeasurableSpace W] [MeasurableSpace H] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem changed_exact (A : W → ℝ → E) (hp : ∀ w, Path (U w)) (z : I → ℝ) :
    sample (vector (nonnegative A)) (clockVector U z) = changed A U z := by
  funext p i
  rw [sample,vector,nonnegative,clockVector,max_eq_left ((hp p.2).inverse_nonneg _)]
  rfl

omit [Fintype I] in
theorem stopped_measurable (hm : ∀ i, Measurable (Y i))
    (hn : ∀ t, Measurable (fun g => N g t)) (c : ℝ) :
    Measurable (stopped B Y q N z c) := by
  have h₁ : Measurable (fun a : Ω × ℕ => walk Y a.2 a.1) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun ω => ∑ j ∈ Finset.range n, Y j ω)
    fun_prop
  apply Measurable.of_eval
  intro i
  exact (B (q c)).continuous.measurable.comp
    (h₁.comp (measurable_fst.prodMk ((hn (c*z i)).comp measurable_snd)))

omit [Fintype I] in
theorem scaledCount_measurable (hn : ∀ t, Measurable (fun g => N g t)) (c : ℝ) :
    Measurable (scaledCount q N z c) :=
  Measurable.of_eval fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ)/q c)).comp (hn (c*z i))

#print axioms stopped_exact

end LimitWalk

end NonLocalLib.Application.H3Fifth
