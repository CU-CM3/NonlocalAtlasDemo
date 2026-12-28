module

public import NonLocalLib.Application.H3FifthCountLaw
public import NonLocalLib.Application.H3FifthClockLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Moving from the original forward-sum limit to the count scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}
variable {T : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ} {U : W → ℝ → ℝ} {q b : ℝ → ℝ}

variable {J : ℕ → Ω → ℝ} {g : ℝ → ℝ}

/-- T(n), with the first n waiting times indexed from zero. -/
def totals (J : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :=
  ∑ j ∈ Finset.range n, J j ω

def ordinary (b : ℝ → ℝ) (T : Ω → ℕ → ℝ) (a : I → ℝ) (r : ℝ) (ω : Ω) (i : I) :=
  b r * T ω ⌊r*a i⌋₊

/-- Finite-dimensional forward limit (2.5) on the fixed finite index set. -/
def Forward (I : Type*) [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure W) [IsProbabilityMeasure Q] (b : ℝ → ℝ)
    (T : Ω → ℕ → ℝ) (U : W → ℝ → ℝ) :=
  ∀ a : I → ℝ, (∀ i, 0 < a i) →
    TendstoInDistribution (ordinary b T a) atTop (fun w i => U w (a i)) (fun _ => P) Q

omit [Fintype I] in
theorem totals_measurable (hm : ∀ j, Measurable (J j)) (n : ℕ) :
    Measurable (fun ω => totals J ω n) := by
  unfold totals
  fun_prop

theorem Forward.along (h : Forward I P Q b T U) (hq : Tendsto q atTop atTop)
    (ha : ∀ i, 0 < a i) :
    TendstoInDistribution (fun c => ordinary b T a (q c)) atTop
      (fun w i => U w (a i)) (fun _ => P) Q := by
  have hl := h a ha
  exact ⟨fun c => hl.forall_aemeasurable (q c),hl.aemeasurable_limit,hl.tendsto.comp hq⟩

theorem normalizer_small (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1)) :
    Tendsto (fun c => b (q c)) atTop (𝓝 0) := by
  apply (hk.div_atTop (tendsto_id (α := ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  exact mul_div_cancel_right₀ _ hc.ne'

theorem measure_of_ae {X : Type*} [NormedAddCommGroup X] {f : ℝ → Ω → X} {l : Ω → X}
    (hm : ∀ c, AEStronglyMeasurable (f c) P)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun c => f c ω) atTop (𝓝 (l ω))) :
    TendstoInMeasure P f atTop l := by
  intro ε hε
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have h : TendstoInMeasure P (fun n : ℕ => f (u n)) atTop l :=
    tendstoInMeasure_of_tendsto_ae (fun n => hm _) (hl.mono fun _ h => h.comp hu)
  exact h ε hε

omit [Fintype I] in
theorem single_wait (hm : ∀ j, Measurable (J j)) (hi : ∀ j, P.map (J j) = P.map (J 0))
    (hk : Tendsto (fun c => b (q c)) atTop (𝓝 0)) (n : ℝ → ℕ) :
    TendstoInMeasure P (fun c ω => b (q c)*J (n c) ω) atTop (fun _ => 0) := by
  have hs : TendstoInMeasure P (fun c ω => b (q c)*J 0 ω) atTop (fun _ => 0) := by
    apply measure_of_ae
    · exact fun _ => (measurable_const.mul (hm 0)).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by simpa using hk.mul_const (J 0 ω)
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  apply (tendstoInMeasure_iff_norm.mp hs ε hε).congr'
  filter_upwards with c
  let B := {x : ℝ | ε ≤ ‖b (q c)*x - 0‖}
  have hb : MeasurableSet B := measurableSet_le measurable_const
    ((measurable_const.mul measurable_id).sub measurable_const).norm
  have he := congrArg (fun m : Measure ℝ => m B) (hi (n c))
  rw [Measure.map_apply (hm _) hb,Measure.map_apply (hm _) hb] at he
  exact he.symm

#print axioms single_wait

end Renewal

end NonLocalLib.Application.H3Fifth
