module

public import NonLocalLib.Application.H9ContinueFirstScheme
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · A common result covering the full range of BDF orders
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

variable [CompleteSpace E] {u₀ : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

-- claim: H9-t2-4@1
/-- Theorem 2.4 for all BDF orders 1–6 with weak time derivatives for the inverse Laplace solution (11). In the
derivative sum i=0,...,k−2 indexes ℓ=i+1. The constant is chosen
before the final time, the mesh and the forcing. -/
theorem all_subdiffusion
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1)
    (hm : sectorial M) (h₁₆ : atOne k (fun z => mu k u₀ z - 1))
    (h₁₇ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k (j+1) (subMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), ∃ C : ℝ, 0 < C ∧
    ∀ T τ : ℝ, 0 < τ → ∀ n : ℕ, 0 < n → n*τ ≤ T →
    ∀ Y : ℕ → ℝ → E, WeakTimeDerivatives Y k T →
    IntegrableOn (weighted (n*τ) (α-1) (Y k)) (Ioo 0 (n*τ)) →
    ∀ v Av : E, graph M v Av →
    ∀ U AU : ℕ → E, (∀ j ≤ n, graph M (U j) (AU j)) → U 0 = v → AU 0 = Av →
    (∀ j, 0 < j → j ≤ n →
      SubStep k τ α (k-2) v Av (init Y) (samples (Y 0) τ) U AU u₀ b j) →
    ‖U n - mild M k α θ v Av 0 0 Y (n*τ)‖ ≤ C*τ^k *
      ((n*τ)^(α-k)*‖Av+Y 0 0‖ +
        (∑ i ∈ range (k-1), (n*τ)^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖) +
        ∫ s in Ioo 0 (n*τ), (n*τ-s)^(α-1)*‖Y k s‖) := by
  rcases hk.eq_or_lt with rfl|hk
  · simpa only [Nat.cast_one,Nat.sub_self,Nat.reduceSub,Finset.range_zero,Finset.sum_empty,
      add_zero,weightedNorm,weighted] using first_order ha ha' hm h₁₆ b
  exact weak_corrected_subdiffusion hk hk' ha ha' hm h₁₆ h₁₇

#print axioms all_subdiffusion

end NonLocalLib.Application.H9Continue
