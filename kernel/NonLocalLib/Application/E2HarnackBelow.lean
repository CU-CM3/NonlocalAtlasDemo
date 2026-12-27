module

public import NonLocalLib.Application.E2HarnackLevel
public import NonLocalLib.Application.E1OscLowerTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Control of the shifted positive tail by the original negative tail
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
def liftCost (μ : Measure E) (p σ : ℝ) := (2:ℝ)^(p-1) * reserve μ p σ

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem minus_remote (hp : 1 < p) (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u) :
    Remote μ p (dim E+σ) (minus u) := by
  intro x r hr
  have h := side_integrable hp hu.neg.measurable hu.neg.tail x hr
  have he : far p (dim E+σ) (minus u) x = side p (dim E+σ) (fun y => -u y) x := by
    funext y
    simp only [minus,far,side,shell,abs_of_nonneg (nonneg _)]
  rw [he]
  exact h

omit [Nontrivial E] in
theorem below (hp : 1 < p) (ht : 0 < t) (ht' : t ≤ R) (hh : 0 < h)
    (hg : Integrable (gain p (dim E+σ)) μ)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (hT : t^σ * outside μ p σ (minus u) o R ≤ h^(p-1)) :
    t^σ * outer μ p σ (fun y => h-u y) o (t/4) ≤ liftCost μ p σ * h^(p-1) := by
  let v := fun y => h-u y
  let J := side p (dim E+σ) v o
  let A := (2:ℝ)^(p-1)
  have ha : 1 ≤ A := one_le_rpow (by norm_num) (sub_nonneg.mpr hp.le)
  have h₁ : ∀ᵐ y ∂μ.restrict (ball o R), J y ≤ (A*h^(p-1)) * shell (dim E+σ) o y := by
    filter_upwards [hn] with y hy
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((rpow_le_rpow (nonneg _)
      (max_le (show h-u y ≤ h by linarith) hh.le) (sub_nonneg.mpr hp.le)).trans
        (le_mul_of_one_le_left (by positivity) ha)) (rad_nn _ _)
  have h₂ (y : E) : J y ≤ (A*h^(p-1))*shell (dim E+σ) o y +
      A*far p (dim E+σ) (minus u) o y := by
    have h₀ : 0 ≤ minus u y := nonneg _
    have hv : clip (v y) ≤ h+minus u y :=
      max_le (by unfold v minus clip;linarith [le_max_left (-u y) (0:ℝ)]) (by linarith)
    have h₃ := (rpow_le_rpow (nonneg _) hv (sub_nonneg.mpr hp.le)).trans
      (sum_power (sub_nonneg.mpr hp.le) hh.le h₀)
    refine (mul_le_mul_of_nonneg_left h₃ (rad_nn (dim E+σ) (o-y))).trans (le_of_eq ?_)
    unfold far shell A
    rw [abs_of_nonneg h₀]
    ring
  have h₄ := compare_tail (by positivity : 0 < t/4) (ht.trans_le ht') (by linarith : t/4 ≤ R)
    hg (minus_remote hp hu) (side_nn _ _ _ _) (by unfold A; positivity) h₁ h₂
  refine (mul_le_mul_of_nonneg_left h₄ (rpow_nonneg ht.le σ)).trans ?_
  unfold liftCost reserve
  rw [mul_add, mul_add, mul_one,add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [div_rpow ht.le (by norm_num : (0:ℝ) ≤ 4), rpow_neg ht.le,rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
    unfold A
    field_simp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hT (zero_le_one.trans ha)

end NonLocalLib.Application.E2.Harnack
