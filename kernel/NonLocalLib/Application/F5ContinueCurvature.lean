module

public import NonLocalLib.Application.F5ContinueCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# F5, Theorem 5.1. Sign and existence of the principal value

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1, pp. 3, 6 and 8–11.
The sign is proved from the variational supersolution condition (2.1),
using nested interior balls as a calibration. The representative is the
one used in the density theorem. No classical smoothness is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s δ : ℝ} {E Ω : Set (Space n)} {e : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

/-- An almost monotonicity bound with a vanishing error gives an
actual finite limit, not just a bound on the limsup. -/
theorem signed_limit {g b : ℝ → ℝ} (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (hu : ∀ δ ∈ Ioc (0:ℝ) (1/8), g δ ≤ b δ)
    (hl : ∀ δ ∈ Ioc (0:ℝ) (1/8), ∀ r ∈ Ioc 0 δ, g δ - b δ ≤ g r) :
    ∃ L ≤ (0:ℝ), Tendsto g (𝓝[>] 0) (𝓝 L) := by
  let S := (fun δ => g δ - b δ) '' Ioc (0:ℝ) (1/8)
  have hn : S.Nonempty := (nonempty_Ioc.mpr (by norm_num)).image _
  have hh : (0:ℝ) ∈ upperBounds S := by
    rintro _ ⟨δ,hδ,rfl⟩
    exact sub_nonpos.mpr (hu _ hδ)
  have hf : BddAbove S := ⟨_,hh⟩
  refine ⟨sSup S,csSup_le hn hh,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) hε)
  obtain ⟨δ,hδ,rfl⟩ := hy
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ.1),hb.eventually (gt_mem_nhds hε)] with r hr hrd hb'
  have h₁ := hl δ hδ r ⟨hr,hrd.le⟩
  have h₂ : g r - b r ≤ sSup S := le_csSup hf ⟨r,⟨hr,hrd.le.trans hδ.2⟩,rfl⟩
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

def integrand (s : ℝ) (E : Set X) (y : X) :=
  (E.indicator (fun _ => (1:ℝ)) y - Eᶜ.indicator (fun _ => (1:ℝ)) y) *
    ‖y‖^(-(n:ℝ)-s)

theorem integrand_identity (s δ : ℝ) (E : Set X) :
    (ball (0:X) δ)ᶜ.indicator (integrand s E) = fun y => phase E y * cut s δ (y-0) := by
  funext y
  by_cases h : δ ≤ ‖y‖
  · by_cases hy : y ∈ E <;> simp [integrand,indicator,phase,cut,power,h,hy]
  simp [indicator,cut,h]

theorem truncation_eq (s δ : ℝ) (E : Set X) :
    (∫ y in (ball (0:X) δ)ᶜ, integrand s E y) = truncated s δ E 0 := by
  rw [← integral_indicator measurableSet_ball.compl,integrand_identity]
  rfl

variable [NeZero n]

theorem integrable_away (hs : 0 < s) (hd : 0 < δ) (he : MeasurableSet E) :
    IntegrableOn (integrand s E) (ball (0:X) δ)ᶜ vol := by
  rw [← integrable_indicator_iff measurableSet_ball.compl,integrand_identity]
  exact int_signed hs hd he 0

-- claim: F5-t5-1@1
/-- The curvature at an interior unit tangent ball exists as a finite
principal value and is nonpositive. The variational comparison is local
in any neighborhood of the contact point. -/
theorem tangent_ball (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hΩ : Ω ∈ 𝓝 (0:X)) (hsup : Supersolution s Ω E) (h₀ : Boundary (0:X) E)
    (hu : ‖e‖=1) (ht : ball (-e) 1 ⊆ E) :
    ∃ L ≤ (0:ℝ), Tendsto (fun δ => ∫ y in (ball (0:X) δ)ᶜ,
      (E.indicator (fun _ => (1:ℝ)) y - Eᶜ.indicator (fun _ => (1:ℝ)) y) *
        ‖y‖^(-(n:ℝ)-s)) (𝓝[>] 0) (𝓝 L) := by
  change ∃ L ≤ (0:ℝ), Tendsto (fun δ => ∫ y in (ball (0:X) δ)ᶜ, integrand s E y)
    (𝓝[>] 0) (𝓝 L)
  have hb : Tendsto (fun δ : ℝ => error n s * δ^(1-s)) (𝓝[>] 0) (𝓝 0) := by
    have hp := sub_pos.mpr hs'
    have hc : Continuous (fun δ : ℝ => error n s * δ^(1-s)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp_rw [truncation_eq]
  exact signed_limit hb
    (fun _ hd => tangent_upper hs hs' he hΩ hsup h₀ hu ht hd.1 hd.2)
    (fun _ hd _ hr => tangent_lower hs hs' hr.1 hr.2 hd.1 hd.2 he hu ht)

#print axioms integrable_away
#print axioms tangent_ball

end NonLocalLib.Application.F5.Curvature
