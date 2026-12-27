module

public import NonLocalLib.Application.E4GainExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Composition of a bounded energy function with a signed power
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o : E}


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

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
variable {x y : ℝ}
theorem pressure_bound (hβ : 1 ≤ β) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |pressure β x-pressure β y| ≤ 2*β*M^(β-1)*|x-y| := by
  exact (upper hβ x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (size_nn x y) (max_le hx hy) (sub_nonneg.mpr hβ))
      (by linarith)) (abs_nonneg _))

omit [μ.IsAddHaarMeasure] in
theorem pressure_space {ν : Measure E} [SFinite ν] (hp : 0 < p) (hβ : 1 ≤ β)
    (hv : Space ν p a v) (hM : 0 ≤ M) (hb : ∀ᵐ x ∂ν, |v x| ≤ M) :
    Space ν p a (fun x => pressure β (v x)) := by
  have hm := hv.measurable
  let L := 2*β*M^(β-1)
  have hL : 0 ≤ L := by unfold L; have := zero_le_one.trans hβ; positivity
  have hj : Measurable (fun x => pressure β (v x)) := by unfold pressure;fun_prop
  refine ⟨hj,?_,?_⟩
  · refine (hv.finite.const_mul (L^p)).mono_nonneg (by
      exact (continuous_abs.measurable.comp hj).pow_const _ |>.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [hb] with x hx
    have h := pressure_bound hβ hx (by simpa using hM : |(0:ℝ)| ≤ M)
    rw [pressure_zero,sub_zero,sub_zero] at h
    exact (rpow_le_rpow (abs_nonneg _) h hp.le).trans_eq (mul_rpow hL (abs_nonneg _))
  refine (hv.seminorm.const_mul (L^p)).mono_nonneg (by
    unfold density radial pressure;apply Measurable.aestronglyMeasurable;fun_prop)
    (Eventually.of_forall fun _ => mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,Measure.quasiMeasurePreserving_snd.ae hb] with z hx hy
  have h := rpow_le_rpow (abs_nonneg _) (pressure_bound hβ hx hy) hp.le
  rw [mul_rpow hL (abs_nonneg _)] at h
  unfold density
  rw [mul_left_comm (L^p)]
  exact mul_le_mul_of_nonneg_left h (rad_nn _ _)

end NonLocalLib.Application.E4.Gain
