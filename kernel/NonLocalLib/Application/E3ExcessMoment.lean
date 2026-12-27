module

public import NonLocalLib.Application.E3ExcessControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Lower exponents on a finite measure set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {θ α : ℝ}

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

theorem lesser (hx : 0 ≤ X) (hH : 0 < H) (ha : 0 < a) (hq : a ≤ q) :
    X^a ≤ H^a + H^a / H^q * X^q := by
  rcases le_total X H with h|h
  · exact (rpow_le_rpow hx h ha.le).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  have h₀ := rpow_le_rpow_of_exponent_le ((one_le_div hH).mpr h) hq
  rw [div_rpow hx hH.le,div_rpow hx hH.le] at h₀
  rw [div_mul_eq_mul_div,mul_comm (H^a),← div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mp h₀

omit [NormedAddCommGroup E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem smaller_moment {ν : Measure E} [IsFiniteMeasure ν] (hm : Measurable u)
    (ha : 0 < a) (hq : a ≤ q) (hH : 0 < H)
    (hi : Integrable (fun x => |u x|^q) ν) :
    Integrable (fun x => |u x|^a) ν ∧
    (∫ x, |u x|^a ∂ν) ≤ ν.real univ * H^a + H^a / H^q * (∫ x, |u x|^q ∂ν) := by
  have hj := (integrable_const (μ := ν) (H^a)).add (hi.const_mul (H^a/H^q))
  have hle : ∀ᵐ x ∂ν, |u x|^a ≤ H^a + H^a / H^q * |u x|^q :=
    Eventually.of_forall (fun x => lesser (abs_nonneg _) hH ha hq)
  have hn : ∀ᵐ x ∂ν, 0 ≤ |u x|^a := Eventually.of_forall (fun x => by positivity)
  refine ⟨hj.mono_nonneg (show Measurable (fun x => |u x|^a) by fun_prop).aestronglyMeasurable
    hn hle,?_⟩
  refine (integral_mono_of_nonneg hn hj hle).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (H^a)) (hi.const_mul (H^a/H^q)),integral_const,smul_eq_mul,
    integral_const_mul]

omit [BorelSpace E] [Nontrivial E] in
theorem moment_int (hu : Space (μ.restrict (ball o R)) p a u) (hb : 0 < b)
    (h : b ≤ p) : Integrable (fun x => |u x|^b) (μ.restrict (ball o R)) := by
  let _ := finite_ball μ o R
  exact (smaller_moment hu.measurable hb h zero_lt_one hu.finite).1

end NonLocalLib.Application.E3.Excess
