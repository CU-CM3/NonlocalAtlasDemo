module

public import NonLocalLib.Application.E2HarnackBelow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Two-sided control outside the working ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}
def farCost (μ : Measure E) (p σ C : ℝ) := (2:ℝ)^(p-1) * (price μ p σ + C) + 1

omit [Nontrivial E] in
theorem minus_smaller (hp : 1 < p) (ht : 0 < t) (ht' : t ≤ R)
    (hg : Integrable (gain p (dim E+σ)) μ)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) :
    outside μ p σ (minus u) o t ≤ outside μ p σ (minus u) o R := by
  let J := far p (dim E+σ) (minus u) o
  have h₁ : ∀ᵐ y ∂μ.restrict (ball o R), J y ≤ 0 * shell (dim E+σ) o y := by
    filter_upwards [hn] with y hy
    simp [J,far,minus,clip,max_eq_right (neg_nonpos.mpr hy),Real.zero_rpow (sub_pos.mpr hp).ne']
  have h₂ (y : E) : J y ≤ 0 * shell (dim E+σ) o y + 1*J y := by simp
  have hb := compare_tail ht (ht.trans_le ht') ht' hg
    (minus_remote hp hu) (far_nn _ _ _ _) le_rfl h₁ h₂
  rw [zero_mul,zero_add,one_mul] at hb
  exact hb

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [Nontrivial E] in
theorem far_split (hp : 1 < p) (hh : 0 < h) (a : ℝ) (o y : E) (u : E → ℝ) :
    far p a u o y ≤ 2^(p-1)*(h^(p-1)*shell a o y +
      side p a (fun x => -(h-u x)) o y) + far p a (minus u) o y := by
  by_cases hy : u y ≤ 0
  · have he : |minus u y| = |u y| := by
      rw [show minus u y = -u y from max_eq_left (neg_nonneg.mpr hy),abs_neg]
    rw [far,far,he]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by positivity) (rad_nn _ _)) (side_nn _ _ _ _ _)))
  refine le_trans ?_ (le_add_of_nonneg_right (far_nn _ _ _ _ _))
  have h₀ : |u y| ≤ h + clip (-(h-u y)) := by
    rw [abs_of_nonneg (le_of_not_ge hy)]
    unfold clip
    linarith [le_max_left (-(h-u y)) (0:ℝ)]
  have h₁ := (rpow_le_rpow (abs_nonneg _) h₀ (sub_nonneg.mpr hp.le)).trans
    (sum_power (sub_nonneg.mpr hp.le) hh.le (nonneg _))
  refine (mul_le_mul_of_nonneg_left h₁ (rad_nn a (o-y))).trans_eq ?_
  unfold side shell
  ring

end NonLocalLib.Application.E2.Harnack
