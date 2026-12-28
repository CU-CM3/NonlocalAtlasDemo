module

public import NonLocalLib.Application.H3NoCeiling
public import NonLocalLib.Application.H3InverseLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The asymptotic inverse and the renewal theorem

Starting with (2.3), the positive stable process of Section 2 and the scale relation (3.6). The inverse scale escapes because positive terms eventually avoid each finite list of normalization factors.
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
open NonLocalLib.Kernel.InverseClock NonLocalLib.Application.H3

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : ℕ → Ω → ℝ} {b : ℕ → ℝ} {U : W → ℝ → ℝ} {β s t : ℝ}

variable {q : ℝ → ℝ} {I : Type*} [Fintype I]

theorem scale_infinite (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) :
    Tendsto q atTop atTop := by
  have escape (n : ℕ) : ∀ᶠ r in atTop, ⌊q r⌋₊ ≠ n := by
    by_cases hb : 0 < b n
    · filter_upwards [(normalizer_small hk).eventually (gt_mem_nhds hb)] with r hr he
      exact hr.ne (congrArg b he)
    filter_upwards [positive_normalizer hk] with r hr he
    exact hb (by rwa [← he])
  apply tendsto_atTop.2
  intro a
  obtain ⟨m,hm⟩ := exists_nat_gt a
  filter_upwards [eventually_all_finset (Finset.range (m+1)) |>.mpr (fun n _ => escape n)] with r hr
  have ht : m+1 ≤ ⌊q r⌋₊ := le_of_not_gt fun h => hr _ (Finset.mem_range.mpr h) rfl
  have hl := (Nat.le_floor_iff' (Nat.succ_ne_zero m)).mp ht
  exact hm.le.trans ((Nat.cast_le.mpr (Nat.le_succ m)).trans hl)

/-- Theorem 3.2, p. 629. The last renewal index exists at every
nonnegative time on one full-measure event, and the rescaled counts
converge jointly in distribution to first passages of the positive
stable process. Arbitrary finite sets of times, including zero. -/
theorem finite_wait_limit (p : Attracted P Q J b U) (c : Law Q U β)
    (h : Separated Unit Q U) (hi : Separated I Q U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1))
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∀ᵐ ω ∂P, ∀ t ≥ 0, IsGreatest {n | totals J ω n ≤ t} (renewals J ω t)) ∧
    TendstoInDistribution (scaledCount q (renewals J) z) atTop
      (clockVector U z) (fun _ => P) Q := by
  have hq := scale_infinite hk
  have hg := no_ceiling p c h hq hk
  constructor
  · filter_upwards [hg] with ω hω
    intro t ht
    have he (n : ℕ) : n ≤ renewals J ω t ↔ totals J ω n ≤ t := by
      simpa only [totals,version,hω,↓reduceIte] using renewal_iff J ω t ht n
    exact ⟨(he _).mp le_rfl,fun n hn => (he n).mpr hn⟩
  obtain ⟨V,hV,hm,he⟩ := Dependence.modification c.valid c.eval
  have f : Forward I P Q (normal b) (totals J) V := by
    intro a ha
    refine (p.forward c h hi a ha).congr (fun _ => EventuallyEq.rfl) ?_
    filter_upwards [he] with w hw
    rw [hw]
  have mv (j) : P.map (version J j) = P.map (version J 0) := by
    rw [Measure.map_congr (version_values hg j),Measure.map_congr (version_values hg 0),
      (p.dist j).map_eq]
  have lim := joint_count_limit z hz (renewal_iff J) (renewals_measurable p.measure) hV hm
    (hq.eventually (eventually_gt_atTop 0)) (positive_normalizer hk) hk
    (fun a ha => (f.version_law hg).shift (version_measurable p.measure) mv hq hk ha)
    (fun r hr t => by
      filter_upwards [c.atomless hr t,he] with w hh e
      rw [← e]
      exact hh)
  refine lim.congr (fun _ => EventuallyEq.rfl) ?_
  filter_upwards [he] with w hw
  funext i
  change inverse (V w) _ = inverse (U w) _
  rw [hw]

#print axioms scale_infinite
#print axioms finite_wait_limit


end NonLocalLib.Application.H3.Clock
