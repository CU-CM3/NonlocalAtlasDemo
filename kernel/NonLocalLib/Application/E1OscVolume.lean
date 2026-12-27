module

public import NonLocalLib.Application.E1OscSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Volumes and the two alternatives on the outer annulus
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

theorem volume_formula (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hR : 0 < R) :
    μ.real (ball o R) = unitVol μ * R^(dim E) :=
  (E1Interior.base_eq μ o hR).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem dim_one : 1 ≤ dim E := by
  unfold dim
  exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))

theorem annulus_size (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hR : 0 < R) :
    2 * capacity μ R ≤ μ.real (ball o (2*R) \ ball o R) := by
  have hv := unit_pos μ
  have hin : ball o R ⊆ ball o (2*R) := ball_subset_ball (by linarith)
  rw [measureReal_sdiff (μ := μ) hin measurableSet_ball measure_ball_lt_top.ne,
    volume_formula μ o (by positivity),volume_formula μ o hR,capacity,
    mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le]
  have hn : (2:ℝ) ≤ (2:ℝ)^(dim E) := by
    simpa using rpow_le_rpow_of_exponent_le one_le_two (dim_one (E := E))
  linarith only [mul_le_mul_of_nonneg_right hn
    (show 0 ≤ unitVol μ * R^(dim E) by positivity)]

def low (u : E → ℝ) (o : E) (R : ℝ) :=
  (ball o (2*R) \ ball o R) ∩ {y | u y ≤ 0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem low_meas (hu : Measurable u) (o : E) (R : ℝ) : MeasurableSet (low u o R) :=
  (measurableSet_ball.diff measurableSet_ball).inter (measurableSet_le hu measurable_const)

theorem alternatives (μ : Measure E) [μ.IsAddHaarMeasure] (u : E → ℝ) (o : E) (hR : 0 < R) :
    capacity μ R ≤ μ.real (low u o R) ∨
    capacity μ R ≤ μ.real (low (fun x => -u x) o R) := by
  have he : ball o (2*R) \ ball o R = low u o R ∪ low (fun x => -u x) o R := by
    apply Subset.antisymm
    · intro x hx
      rcases le_total (u x) 0 with h|h
      · exact Or.inl ⟨hx,h⟩
      exact Or.inr ⟨hx,neg_nonpos.mpr h⟩
    exact union_subset inter_subset_left inter_subset_left
  have h := annulus_size μ o hR
  rw [he] at h
  have h' := h.trans (measureReal_union_le _ _)
  by_contra! hn
  linarith only [h',hn.1,hn.2]

end NonLocalLib.Application.E1.Osc
