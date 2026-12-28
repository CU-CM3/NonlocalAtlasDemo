module

public import NonLocalLib.Application.H3ForwardLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · No accumulation of renewal times

Use the positive unit limit and the asymptotic inverse normalizer to rule out an infinite history below a finite ceiling. All exceptional sets are controlled simultaneously.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel IndependentLimits NonLocalLib.Application.H3Fifth
open Spatial Renewal
open PositiveTransform

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : ℕ → Ω → ℝ} {b : ℕ → ℝ} {U : W → ℝ → ℝ} {β s t : ℝ}

variable {q : ℝ → ℝ}
def normal (b : ℕ → ℝ) (r : ℝ) := b ⌊r⌋₊

theorem no_ceiling (p : Attracted P Q J b U) (c : Law Q U β)
    (h : Separated Unit Q U) (hq : Tendsto q atTop atTop)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ω ∈ good J := by
  apply (ae_all_iff.mpr p.nonneg).and
  rw [ae_all_iff]
  intro m
  let z : Unit → ℝ := fun _ => 1
  let g (r : ℝ) : Ω → Unit → ℝ := fun _ _ => -(normal b (q r)*(m:ℝ))
  have hg : TendstoInMeasure P g atTop (fun _ => (0:Unit → ℝ)) := by
    apply measure_of_ae
    · exact fun _ => aestronglyMeasurable_const
    exact Eventually.of_forall fun _ => tendsto_pi_nhds.mpr fun i => by
      simpa only [g,zero_mul,neg_zero,Pi.zero_apply] using ((normalizer_small hk).mul_const (m:ℝ)).neg
  have hf : Forward Unit P Q (normal b) (totals J) U := p.forward c h h
  have hu := (hf.along hq (a := z) (fun _ => one_pos)).add_of_tendstoInMeasure_const hg
    (fun _ => aemeasurable_const)
  simp only [add_zero] at hu
  have hs : ∀ i : Unit, ∀ᵐ w ∂Q, U w (z i) ≠ (0:Unit → ℝ) i :=
    fun _ => c.positive.mono fun _ hw => hw.ne'
  have hv := above_limit (k := fun _ => 1) tendsto_const_nhds hu hs
  have hz : Q {w | ∀ i, (0:Unit → ℝ) i ≤ U w (z i)} = 1 := by
    have he : Q {w | 0 ≤ U w 1} = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_le measurable_const (c.eval 1 zero_le_one))).mp
        (c.positive.mono fun _ hw => hw.le)
    simpa [z] using he
  rw [hz] at hv
  apply (mem_ae_iff_prob_eq_one (measurable_room p.measure m)).mpr
  refine (prob_le_one).antisymm (le_of_tendsto hv ?_)
  filter_upwards [positive_normalizer hk] with r hr
  apply measure_mono
  intro ω hω
  refine ⟨⌊q r*z ()⌋₊,?_⟩
  have hh := hω ()
  simp only [Pi.add_apply,Pi.zero_apply,mul_zero,ordinary,g,← sub_eq_add_neg,sub_pos] at hh
  exact (mul_lt_mul_iff_right₀ hr).mp hh

#print axioms no_ceiling

end NonLocalLib.Application.H3.Clock
