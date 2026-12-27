module

public import NonLocalLib.Application.E1OscRecenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Choosing the new interval by the sign on the annulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

theorem Reduce.from_low (hc : Reduce μ p σ L (reserve μ p σ) ε b P)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hg : dim E*b < σ) (hP : 1 ≤ P)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hH : 0 < H) (hr : 0 < r) (hr' : r ≤ R) (hin : ball o R ⊆ Ω)
    (ht : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ H)
    (hT : r^σ * outside μ p σ u o R ≤ (ε*H)^(p-1))
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hF : P*R^(σ-dim E*b)*F ≤ (ε*H/2)^(p-1))
    (h₀ : capacity μ r ≤ μ.real (low u o r)) :
    ∀ᵐ x ∂μ.restrict (ball o (r/4)), u x ≤ H-ε*H/2 := by
  have hg₀ : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hi : ball o r ⊆ ball o R := ball_subset_ball hr'
  have hh : ε*H ≤ H/2 := by nlinarith
  have ht' := ht.mono fun x hx => (le_abs_self (u x)).trans hx
  have h₁ := lower_tail hp hr hr' (mul_pos he hH) (hh.trans (half_le_self hH.le))
    hu.tail ht' hT hg₀
  have h₂ := hu.shift hp hg₀ (H-ε*H)
  have h₃ : ∀ᵐ x ∂μ.restrict (ball o r), u x-(H-ε*H) ≤ ε*H := by
    filter_upwards [ae_mono (Measure.restrict_mono hi le_rfl) ht'] with x hx
    linarith
  have h₄ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hr.le hr' (sub_pos.mpr hg).le) (zero_le_one.trans hP)) hf.nonneg).trans hF
  have h₅ := hc Ω K₀ f _ o r H F (low u o r) h₂ (hi.trans hin) hr hH
    (low_meas hu.measurable o r) (fun _ hx => hx.1.2) (fun _ hx => hx.1.1)
    (fun x hx => by linarith only [show u x ≤ 0 from hx.2,hh])
    h₀ h₃ (hf.shrink hi measurableSet_ball) h₁ h₄
  filter_upwards [h₅] with x hx
  linarith only [hx]

omit [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem outside_neg (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :
    outside μ p σ (fun x => -u x) o r = outside μ p σ u o r := by
  simp only [E4.Bound.outside,far,abs_neg]

theorem Reduce.interval (hc : Reduce μ p σ L (reserve μ p σ) ε b P)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hg : dim E*b < σ) (hP : 1 ≤ P)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hH : 0 < H) (hr : 0 < r) (hr' : r ≤ R) (hin : ball o R ⊆ Ω)
    (ht : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ H)
    (hT : r^σ * outside μ p σ u o R ≤ (ε*H)^(p-1))
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hF : P*R^(σ-dim E*b)*F ≤ (ε*H/2)^(p-1)) :
    ∃ c : ℝ, |c| ≤ H ∧ ∀ᵐ x ∂μ.restrict (ball o (r/4)), |u x-c| ≤ (1-ε/4)*H := by
  have hin' : ball o (r/4) ⊆ ball o R := ball_subset_ball (by linarith)
  have ht' := ae_mono (Measure.restrict_mono hin' le_rfl) ht
  have he₀ : 0 < ε*H := mul_pos he hH
  have hh : ε*H ≤ H/2 := by nlinarith
  rcases alternatives μ u o hr with h|h
  · have hv := hc.from_low hp hs hs' hg hP he he' hu hH hr hr' hin ht hT hf hF h
    refine ⟨-(ε*H/4),abs_le.mpr (by constructor <;> linarith),?_⟩
    filter_upwards [ht',hv] with x hx hy
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have hn : ∀ᵐ x ∂μ.restrict (ball o R), |-u x| ≤ H := by simpa only [abs_neg] using ht
  rw [← outside_neg] at hT
  have hv := hc.from_low hp hs hs' hg hP he he' hu.neg hH hr hr' hin hn hT hf.neg hF h
  refine ⟨ε*H/4,abs_le.mpr (by constructor <;> linarith),?_⟩
  filter_upwards [ht',hv] with x hx hy
  rw [abs_le] at hx ⊢
  constructor <;> linarith

end NonLocalLib.Application.E1.Osc
