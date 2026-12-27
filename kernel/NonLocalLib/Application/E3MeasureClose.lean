module

public import NonLocalLib.Application.E3MeasureIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Control arbitrary intermediate radii by the same decreasing sequence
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
def Nearby (l R K : ℝ) (e mns : ℝ → ℝ) :=
  ∀ r t, 0 < r → r ≤ R → l*r ≤ t → t ≤ r → |mns t-mns r| ≤ K*e r

theorem Iteration.bottom (h : Iteration l R e bgt) :
    ∃ A, 0 ≤ A ∧ (∀ i, A ≤ bgt (rad l R i)) ∧
      Tendsto (fun i => bgt (rad l R i)) atTop (𝓝 A) := by
  have hl : BddBelow (range (fun i => bgt (rad l R i))) :=
    ⟨0,by rintro _ ⟨i,rfl⟩;exact h.positive _ (h.pos i)⟩
  exact ⟨_,le_ciInf (fun i => h.positive _ (h.pos i)),ciInf_le hl,tendsto_atTop_ciInf h.dec hl⟩

theorem Iteration.compare (h : Iteration l R e bgt) (hK : 0 < K)
    (hn : Nearby l R K e mns) (ha : ∀ i, A ≤ bgt (rad l R i))
    (i : ℕ) (ht : 0 < t) (ht' : t ≤ rad l R i) :
    |mns t-mns (rad l R i)| ≤ K*(bgt (rad l R i)-A) := by
  obtain ⟨m,hm⟩ := (h.down.eventually_lt_const ht).exists
  have hg : rad l R (i+m) ≤ t :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.ratio.le h.small.le
      (Nat.le_add_left m i)) h.initial.le).trans hm.le
  clear hm
  induction m generalizing i with
  | zero =>
    rw [Nat.add_zero] at hg
    rw [le_antisymm ht' hg,sub_self,abs_zero]
    exact mul_nonneg hK.le (sub_nonneg.mpr (ha i))
  | succ m ih =>
    have h₀ := h.telescope i
    have h₁ := fun t => hn _ t (h.pos i) (h.le i)
    rw [← rad_next] at h₁
    rcases le_total (rad l R (i+1)) t with h₂|h₂
    · exact (h₁ t h₂ ht').trans (mul_le_mul_of_nonneg_left (by linarith [ha (i+1)]) hK.le)
    have h₃ := h₁ _ le_rfl (by rw [rad_next];exact mul_le_of_le_one_left (h.pos i).le h.small.le)
    rw [show i+m.succ = (i+1)+m by omega] at hg
    have h₄ := ih (i+1) h₂ hg
    exact (abs_sub_le _ _ _).trans ((add_le_add h₄ h₃).trans (by
      linarith only [mul_le_mul_of_nonneg_left h₀ hK.le]))

end NonLocalLib.Application.E3.MeasureData
