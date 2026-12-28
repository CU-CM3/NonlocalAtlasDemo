module

public import NonLocalLib.Application.H3FifthUnshiftedCounts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The forward law rules out an infinite number of renewals in finite time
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

def Room (J : ℕ → Ω → ℝ) (m : ℕ) := {ω | ∃ n, (m:ℝ) < totals J ω n}

theorem measurable_room (hm : ∀ n, Measurable (J n)) (m : ℕ) : MeasurableSet (Room J m) := by
  rw [Room,Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun n => measurableSet_lt measurable_const (totals_measurable hm n))

omit [Fintype I] in
theorem positive_normalizer (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1)) :
    ∀ᶠ c in atTop, 0 < b (q c) := by
  filter_upwards [hk.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)]
    with c h₁ h₂
  exact pos_of_mul_pos_left h₁ h₂.le

theorem Forward.unbounded [Nonempty I] (h : Forward I P Q b (totals J) U)
    (hm : ∀ j, Measurable (J j)) (hq : Tendsto q atTop atTop)
    (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1)) (hc : Kinetic.ClockLaw Q U g β)
    (m : ℕ) : ∀ᵐ ω ∂P, ω ∈ Room J m := by
  let A : I → ℝ := fun _ => 1
  let f (c : ℝ) : Ω → I → ℝ := fun _ _ => -(b (q c)*(m:ℝ))
  have hf : TendstoInMeasure P f atTop (fun _ => (0:I → ℝ)) := by
    apply measure_of_ae
    · exact fun _ => aestronglyMeasurable_const
    exact Eventually.of_forall fun _ => tendsto_pi_nhds.mpr fun i => by
      simpa only [f,zero_mul,neg_zero,Pi.zero_apply] using ((normalizer_small hk).mul_const
        (m:ℝ)).neg
  have h₁ := (h.along hq (a := A) (fun _ => one_pos)).add_of_tendstoInMeasure_const hf
    (fun _ => aemeasurable_const)
  simp only [add_zero] at h₁
  have hs : ∀ i : I, ∀ᵐ w ∂Q, U w (A i) ≠ (0:I → ℝ) i :=
    fun _ => Eventually.of_forall (fun w => (hc.positive w).ne')
  have h₂ := above_limit (k := fun _ => 1) tendsto_const_nhds h₁ hs
  have hu : {w | ∀ i, (0:I → ℝ) i ≤ U w (A i)} = univ :=
    eq_univ_of_forall fun w _ => (hc.positive w).le
  rw [hu,measure_univ] at h₂
  apply (mem_ae_iff_prob_eq_one (measurable_room hm m)).mpr
  refine (prob_le_one).antisymm (le_of_tendsto h₂ ?_)
  filter_upwards [positive_normalizer hk] with c hpos
  apply measure_mono
  intro ω hω
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⌊q c*A i⌋₊,?_⟩
  have hh := hω i
  simp only [Pi.add_apply,Pi.zero_apply,mul_zero,ordinary,f,← sub_eq_add_neg,sub_pos] at hh
  exact (mul_lt_mul_iff_right₀ hpos).mp hh

#print axioms Forward.unbounded

end Renewal

end NonLocalLib.Application.H3Fifth
