module

public import NonLocalLib.Application.E4BoundBulk
public import NonLocalLib.Application.E4BoundLoad
public import NonLocalLib.Application.E4BoundStepTools
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · One step for the nonhomogeneous problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem weight_le (hp : 1 < p) (hc : Ramp o r g φ) (u : E → ℝ) (t : ℝ) (x : E) :
    multiplier p (above u t) φ x ≤ product (above u t) φ x := by
  apply mul_le_mul_of_nonneg_left _ (nonneg _)
  rcases (hc.pos x).eq_or_lt with h|h
  · rw [← h,zero_rpow (zero_lt_one.trans hp).ne']
  simpa using rpow_le_rpow_of_exponent_ge h (hc.top x) hp.le

theorem main_step [Nontrivial E] (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hw : Works μ p σ b τ Z d) (hZ : 1 ≤ Z) (hk : 0 ≤ k) (hH : 0 < H)
    (hR : 0 < R) (hr : r ≤ R) (hτ : 0 < τ) (hρ : τ*R ≤ r)
    (ht : t-k = H/d) (hin : ball o R ⊆ Ω)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) f u) (hT : tailSize μ p σ u o (τ*R) ≤ H)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : R^(σ-dim E*b)*F ≤ H^(p-1))
    (hJ : moment μ (ball o r) p k u ≤ target μ p R H Z d) :
    moment μ (ball o (r-2*(R/d))) p t u ≤ target μ p R H Z (2*d) := by
  let _ := finite_ball μ o r
  have hd := zero_lt_one.trans_le hw.scale
  have h₀ := div_pos hR hd
  have ht' : 0 ≤ t := by linarith only [ht, hk,div_pos hH hd]
  have hc := ramp o r h₀
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hb₀ : ball o r ⊆ ball o R := ball_subset_ball hr
  have hi := hb₀.trans hin
  have hu' := restrict_space hu.localSpace (hi.trans hu.incl)
  have he := energy_local hp hs hk hH hw.scale hR hr hτ hρ ht hc hi hu hT hgain
  obtain ⟨hv,hw'⟩ := test_space hp ht' h₀ hc hu' hgain
  have h₁ := width_pos hR hd Z
  have h₂ := height_pos hH hd
  have hp' := zero_lt_one.trans hp
  refine (inner_moment hc h₀ hv.finite).trans (le_trans ?_ (hw.next hR hH))
  apply moment_bound hp hs hb hg h₁ h₂ hv.measurable hv.finite hv.seminorm ?_
    (from_target hp' hk ht hH hd hu' hv.measurable hJ)
    hu.meas (hf.shrink hb₀ measurableSet_ball) hw'.measurable
    (fun x => mul_nonneg (nonneg _) (rpow_nonneg (hc.pos x) _)) (weight_le hp hc u t)
    (by unfold sourceCoeff; positivity) he (hw.bulk_bound hp' hτ hR hH hJ)
    (from_scaled h₁ h₂ (hw.scaled hR hH hf.nonneg hF))
  intro x hx
  exact (closedBall_subset_closedBall (width_le hR hw.scale hZ)).trans
    (hc.innerGap x (right_ne_zero_of_mul hx))

#print axioms main_step

end NonLocalLib.Application.E4.Bound
