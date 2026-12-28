module

public import NonLocalLib.Application.H3FifthClockTail

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Compact containment after the renewal time change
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
namespace CompactWalk
open Stopping
open Spatial Renewal Payoff LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}
variable {u : ℕ → ℝ} {T : ℝ}

-- claim: H3-t4-2@1
/-- Journal pp. 631–632. The compact containment estimate survives
the actual renewal time change. One terminal observation controls the
whole monotone clock. The spatial first-exit argument controls the path
over this enlarged operational interval. No M1 topology is assumed. -/
theorem containment [ProperSpace E] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha' : ∀ t, Measurable (fun w => A w t))
    (hw : Forward I R L b (totals J) U) (hjm : ∀ n, Measurable (J n))
    (hji : ∀ n, R.map (J n) = R.map (J 0)) (hjp : ∀ n, ∀ᵐ ω ∂R, 0 ≤ J n ω)
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (hclock : Kinetic.ClockLaw L U g β) (ht : 0 ≤ T) (hu : Tendsto u atTop atTop)
    (hη : 0 < η) :
    ∃ D : Set E, IsCompact D ∧ ∀ᶠ n : ℕ in atTop,
      P.prod R {p | ∃ t ∈ Icc (0:ℝ) T, ctrw B Y q J (u n) p t ∉ D} < η := by
  obtain ⟨γ,hγ,hγ'⟩ := finite_threshold Bool hη
  have h₁ : γ+γ < η := by simpa [two_mul] using hγ'
  obtain ⟨C,hC,hb⟩ := clock_tail hw hjm hji hjp hq hk hclock ht hu hγ
  obtain ⟨D,hD,hh⟩ := compact_containment hm hi hd hs hc ha' (hq.comp hu) hγ hC.le
  refine ⟨D,hD,?_⟩
  filter_upwards [hh,hu.eventually (eventually_gt_atTop 0),
    (hq.comp hu).eventually (eventually_gt_atTop 0)] with n hn hx hx'
  let F := {ω | ∃ t ∈ Icc (0:ℝ) C, scaled B Y (q (u n)) ω t ∉ D}
  let G' := {p | C < (renewals J p (u n*T):ℝ)/q (u n)}
  have hh' : P.prod R ((F ×ˢ univ) ∪ (univ ×ˢ G')) < η := by
    apply (measure_union_le _ _).trans_lt
    rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
    exact (add_le_add hn.le (hb n).le).trans_lt h₁
  refine lt_of_le_of_lt (measure_mono ?_) hh'
  rintro p ⟨t,ht',hp⟩
  by_cases hg : p.2 ∈ G'
  · exact Or.inr ⟨mem_univ _,hg⟩
  have hq' : 0 < q (u n) := hx'
  have h₂ := count_mono J p.2 (mul_nonneg hx.le ht'.1)
    (mul_le_mul_of_nonneg_left ht'.2 hx.le)
  have h₃ : (renewals J p.2 (u n*t):ℝ)/q (u n) ≤ C :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) hq'.le).trans (le_of_not_gt hg)
  refine Or.inl ⟨⟨_,⟨by positivity,h₃⟩,?_⟩,mem_univ _⟩
  rw [at_index B Y hq']
  exact hp

#print axioms containment

end CompactWalk

end NonLocalLib.Application.H3Fifth
