module

public import NonLocalLib.Application.E3LowerStack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Exhaustion of the potential interval and divergence test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound hiding rad

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem SmallRatio.unite (h : SmallRatio p σ l) (hR : 0 < R) :
    (⋃ i, Ioc (rad l R i/4) (R/4)) = Ioc 0 (R/4) := by
  apply Subset.antisymm (iUnion_subset (fun i =>
    Ioc_subset_Ioc (div_nonneg (h.pos hR i).le (by norm_num)) le_rfl))
  intro t ht
  obtain ⟨i,hi⟩ := ((h.down R).eventually_lt_const (show 0 < 4*t from
    mul_pos (by norm_num) ht.1)).exists
  exact mem_iUnion.mpr ⟨i,by linarith,ht.2⟩

theorem SmallRatio.integral (h : SmallRatio p σ l) (hR : 0 < R)
    {F : ℝ → ℝ} (hi : IntegrableOn F (Ioc 0 (R/4)) volume)
    (hb : ∀ i, (∫ t in Ioc (rad l R i/4) (R/4), ‖F t‖) ≤ M) :
    (∫ t in Ioc 0 (R/4), F t) ≤ M := by
  have hs : Monotone (fun i => Ioc (rad l R i/4) (R/4)) :=
    fun i j hij => Ioc_subset_Ioc (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.1.le h.lt.le hij) hR.le)
        (by norm_num)) le_rfl
  rw [← h.unite hR] at hi ⊢
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hs hi
  apply le_of_tendsto ht
  filter_upwards with i
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hb i))

theorem SmallRatio.unbounded (h : SmallRatio p σ l) (R : ℝ) {F : ℝ → ℝ}
    (hi : ∀ i, IntegrableOn F (Ioc (rad l R i/4) (R/4)) volume)
    (hh : ¬ IntegrableOn F (Ioc 0 (R/4)) volume) (M : ℝ) :
    ∃ i, M < ∫ t in Ioc (rad l R i/4) (R/4), ‖F t‖ := by
  have hd := (h.down R).div_const 4
  rw [zero_div] at hd
  by_contra! he
  exact hh (integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hi hd
    (Eventually.of_forall he))

end NonLocalLib.Application.E3.Lower
