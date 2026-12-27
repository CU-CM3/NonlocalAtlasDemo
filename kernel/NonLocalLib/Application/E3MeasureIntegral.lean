module

public import NonLocalLib.Application.E3MeasureNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Sum punctured integrals without assuming Dini integrability
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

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


variable {e bgt mns : ℝ → ℝ} {g₀ : ℕ → ℝ}
theorem Iteration.segment (h : Iteration l R e bgt) (hK : 0 < K)
    (hn : ComparableAt l R K e) (hm : Measurable e) (i : ℕ) :
    IntegrableOn (integrand e) (Ioc (rad l R i) R) volume ∧
      (∫ t in Ioc (rad l R i) R, ‖integrand e t‖) ≤ K/l * (bgt R-bgt (rad l R i)) := by
  induction i with
  | zero => simp [rad_zero]
  | succ i ih =>
    obtain ⟨hi,hi'⟩ := h.one hK hn hm (h.pos i) (h.le i)
    have h₀ := mul_le_of_le_one_left (h.pos i).le h.small.le
    rw [rad_next,← Ioc_union_Ioc_eq_Ioc h₀ (h.le i)]
    refine ⟨hi.union ih.1,?_⟩
    rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.norm ih.1.norm]
    have h₁ := h.telescope i
    rw [rad_next] at h₁
    linarith only [hi',ih.2,mul_le_mul_of_nonneg_left h₁ (div_pos hK h.ratio).le]

theorem Iteration.unite (h : Iteration l R e bgt) :
    (⋃ i, Ioc (rad l R i) R) = Ioc 0 R := by
  apply Subset.antisymm (iUnion_subset (fun i => Ioc_subset_Ioc (h.pos i).le le_rfl))
  intro t ht
  obtain ⟨i,hi⟩ := (h.down.eventually_lt_const ht.1).exists
  exact mem_iUnion.mpr ⟨i,hi,ht.2⟩

theorem Iteration.integrate (h : Iteration l R e bgt) (hK : 0 < K)
    (hn : ComparableAt l R K e) (hm : Measurable e) :
    IntegrableOn (integrand e) (Ioc 0 R) volume ∧
      (∫ t in Ioc 0 R, integrand e t) ≤ K/l*bgt R := by
  have hh := h.segment hK hn hm
  have hb : ∀ i : ℕ, (∫ t in Ioc (rad l R i) R, ‖integrand e t‖) ≤ K/l*bgt R :=
    fun i => (hh i).2.trans (mul_le_mul_of_nonneg_left (sub_le_self _
      (h.positive _ (h.pos i))) (div_pos hK h.ratio).le)
  have hi := integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (fun i => (hh i).1) h.down (Eventually.of_forall hb)
  refine ⟨hi,?_⟩
  have hs : Monotone (fun i => Ioc (rad l R i) R) :=
    fun i j hij => Ioc_subset_Ioc (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h.ratio.le h.small.le hij) h.initial.le) le_rfl
  rw [← h.unite] at hi ⊢
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hs hi
  apply le_of_tendsto ht
  filter_upwards with i
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hb i))

#print axioms Iteration.integrate

end NonLocalLib.Application.E3.MeasureData
