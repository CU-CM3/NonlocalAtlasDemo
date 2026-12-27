module

public import NonLocalLib.Application.E1OscOff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Continuous scalar law tested against Sobolev functions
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

variable {θ α : ℝ}

variable {Φ : ℝ → ℝ}
open E3Signed

def contrast (L : ℝ) := L*L*(L*L)

def frozen (p L : ℝ) (K : E → E → ℝ) (Φ : ℝ → ℝ) (u : E → ℝ) (x y : E) :=
  L*L * EffectiveWeight.adjusted (off K) Φ p u x y

theorem from_law (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (ho : IsOpen Ω) (hu : Space μ p (dim E+σ) u)
    (hl : EffectiveWeight.Law Φ p L) (hΦ : Continuous Φ)
    (hK : Measurable (fun z : E × E => K₀ z.1 z.2))
    (he : Bounds (dim E+σ) L K₀) (hw : Distributional μ Ω K₀ Φ u) :
    Solution μ Ω p (dim E+σ) (contrast L) (frozen p L K₀ Φ u) 0 u := by
  have ha : 0 < dim E+σ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs
  have h₀ := off_bounds ha hl.one he
  have h₁ := EffectiveWeight.comparable hl h₀ u
  have hk := adjusted_upper (μ := μ) hu.measurable hl hΦ (off_meas hK) h₀
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have h₂ := one_le_mul_of_one_le_of_one_le hl.one hl.one
  refine ⟨one_le_mul_of_one_le_of_one_le h₂ h₂,?_,measurable_const,hu.measurable,
    fun _ _ _ => localize hu _,whole_tail hu hp ha.le hg,?_⟩
  · filter_upwards with z
    refine ⟨h₁.lower _ _,?_⟩
    unfold frozen contrast
    rw [mul_assoc (L*L) (L*L)]
    exact mul_le_mul_of_nonneg_left (h₁.upper _ _) (mul_self_nonneg _)
  intro η hη hc hi _
  have h₃ := E3Transfer.transfer ho hp hu hk (reduction hp hl (off_weak hw)) hη hc hi
  have hh : test (frozen p L K₀ Φ u) (gradient p u) η =
      fun z => L*L * test (EffectiveWeight.adjusted (off K₀) Φ p u) (gradient p u) η z := by
    funext z
    unfold test frozen
    ring
  rw [hh,integral_const_mul]
  refine ⟨(test_int hp hu hη hk hu.measurable (fun _ _ => rfl)).const_mul _,?_⟩
  have hz : (∫ z, test (EffectiveWeight.adjusted (off K₀) Φ p u) (gradient p u) η z
      ∂μ.prod μ) = 0 := h₃
  rw [hz]
  simp

#print axioms from_law

end NonLocalLib.Application.E1.Osc
