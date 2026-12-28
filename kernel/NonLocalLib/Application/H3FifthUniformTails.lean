module

public import NonLocalLib.Application.H3FifthStoppedProcess
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Tightness of all spatial marginals over a bounded horizon
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Stopping
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}
variable {τ : Ω → ℕ} {k j : ℕ} {S : Set Ω}
variable {T : Set Ω} {σ : Ω → ℝ} {h : ℝ}

theorem finite_bounds [CompleteSpace E] [Fintype I] [Nonempty I]
    (hs : SpatialMarginals I P Q B Y A) (hu : Tendsto u atTop atTop)
    (hη : 0 < η) {D : Set ℝ} (hf : D.Finite) (hd : ∀ t ∈ D, 0 ≤ t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ D, ∀ n : ℕ,
      P {ω | R < ‖scaled B Y (u n) ω t‖} < η := by
  have hh (t : D) := marginal_tight (subsequence
    (Variation.fixed_time hs (hd t t.property)) hu) hη
  choose R _ hR using hh
  let _ := hf.fintype
  obtain ⟨C,hC⟩ := (Set.finite_range R).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro t ht n
  refine lt_of_le_of_lt (measure_mono ?_) (hR ⟨t,ht⟩ n)
  intro ω hω
  exact lt_of_le_of_lt ((hC (Set.mem_range_self (f := R) ⟨t,ht⟩)).trans (le_max_right _ _)) hω

theorem uniform_tails [CompleteSpace E] [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (hη : 0 < η) (T : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      P {ω | R < ‖scaled B Y (u n) ω t‖} < η := by
  obtain ⟨γ,hγ,hγ'⟩ := finite_threshold Bool hη
  have h₁ : γ+γ < η := by simpa [two_mul] using hγ'
  obtain ⟨d,hd',hh⟩ := Direct.short hm hi hd hs hc ha hu zero_lt_one hγ
  obtain ⟨D,hD,hf,ht⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := (0:ℝ)) (b := T)).totallyBounded d hd'
  obtain ⟨C,hC,hb⟩ := finite_bounds hs hu hγ hf (fun _ h => (hD h).1)
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [hh] with n hn
  intro t h
  obtain ⟨s,hs',hst⟩ := mem_iUnion₂.mp (ht h)
  have hx := hn s t (by simpa [Real.dist_eq,abs_sub_comm] using (Metric.mem_ball.mp hst).le)
  refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    ((add_le_add hx.le (hb s hs' n).le).trans_lt h₁))
  intro ω hω
  change 1+C < ‖scaled B Y (u n) ω t‖ at hω
  change 1 < dist (scaled B Y (u n) ω t) (scaled B Y (u n) ω s) ∨
    C < ‖scaled B Y (u n) ω s‖
  rw [dist_eq_norm]
  by_contra! h₀
  exact hω.not_ge ((norm_le_norm_sub_add _ _).trans (add_le_add h₀.1 h₀.2))

#print axioms uniform_tails

end Stopping

end NonLocalLib.Application.H3Fifth
