module

public import NonLocalLib.Application.H3FifthTranslation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Good endpoints for each small integer block
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Direct
open Spatial LimitWalk Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] in
theorem two_tails {X Z : Ω → E}
    (hx : P {ω | ε/2 ≤ ‖X ω‖} < η) (hz : P {ω | ε/2 ≤ ‖Z ω‖} < η) :
    P {ω | ε < dist (X ω) (Z ω)} ≤ η+η := by
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add hx.le hz.le))
  apply measure_mono
  intro ω hω
  change ε < dist (X ω) (Z ω) at hω
  change ε/2 ≤ ‖X ω‖ ∨ ε/2 ≤ ‖Z ω‖
  rw [dist_eq_norm] at hω
  by_contra! h
  linarith [norm_sub_le (X ω) (Z ω)]

theorem block_size (hd : 0 < d) (hr : 2/d ≤ r) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t-s ≤ d/2) : ((⌊r*t⌋₊-⌊r*s⌋₊:ℕ):ℝ)/r ∈ Icc (0:ℝ) d := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  rw [Nat.cast_sub (Nat.floor_mono (mul_le_mul_of_nonneg_left hst hp.le))]
  linarith [Nat.floor_le (mul_nonneg hp.le (hs.trans hst)),Nat.lt_floor_add_one (r*s),
    mul_le_mul_of_nonneg_left ht hp.le,(div_le_iff₀ hd).mp hr]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] in
theorem measurable_tail (P : Measure Ω) (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E)
    (r ε : ℝ) : Measurable (fun t => P {ω | ε ≤ ‖scaled B Y r ω t‖}) := by
  let f (n : ℕ) := P {ω | ε ≤ ‖B r (walk Y n ω)‖}
  have hm : Measurable (fun t : ℝ => ⌊r * max t 0⌋₊) := by fun_prop
  exact (measurable_of_countable f).comp hm

theorem good_pairs [Fintype I] [Nonempty I] (hs : SpatialMarginals I P Q B Y A)
    (hc : ∀ w, IsCadlag (A w)) (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (0:ℝ) d,
      ∃ t > 0, P {ω | ε < dist (scaled B Y (u n) ω (t+r)) (scaled B Y (u n) ω t)} < η := by
  obtain ⟨γ,hγ,hγ'⟩ := finite_threshold Bool hη
  have h₁ : γ+γ < η := by simpa [two_mul] using hγ'
  obtain ⟨d,hd,hh⟩ := translated_bound (fun n => measurable_tail P B Y (u n) (ε/2))
    (endpoints hs hc ha hu (half_pos he) hγ)
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with n hn
  intro r hr
  obtain ⟨t,ht,h₁',h₂'⟩ := hn r hr
  exact ⟨t,ht,(two_tails h₂' h₁').trans_lt h₁⟩

#print axioms good_pairs

end Direct

end NonLocalLib.Application.H3Fifth
