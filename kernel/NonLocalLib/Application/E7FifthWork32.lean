module

public import NonLocalLib.Application.E7FifthMaximum32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Cancellation of the mobility

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
For (3.13), the pressure contribution to the entropy rate is exactly
the squared gradient of Hu. The proof passes through the calibrated
jump equality for each L² slice.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

def localDensity (μ : ℝ) (U : ℝ → E → ℝ) (G₀ : ℝ → E → E) (z : ℝ × E) :=
  ‖G₀ z.1 z.2‖^2 / (U z.1 z.2+μ)

def localTotal (μ : ℝ) (U : ℝ → E → ℝ) (G₀ : ℝ → E → E) (t : ℝ) :=
  ∫ x, localDensity μ U G₀ (t,x)

def waveTotal (s : ℝ) (W₀ : ℝ → Waves E) (t : ℝ) :=
  Dissipation.gradient s (W₀ t)

theorem Smooth.balance (hu : Smooth s δ μ B u v A₀ J P G w) (hs : Orders E s)
    (hm : 0 < μ) :
    rate u v (slope μ) = -(δ * localCost u G (mobility μ)) - Dissipation.gradient s w := by
  have he : jumpTest (Dissipation.order E s) u (correction μ (entropy μ) (slope μ)) = diff (Dissipation.order E s) u := by
    funext p
    rw [jumpTest,diff,correction_regular hm (hu.range _).1,correction_regular hm (hu.range _).1]
    ring
  rw [hu.identity (regular B hm),he,Dissipation.gradient]
  exact congrArg (fun a => -(δ * localCost u G (mobility μ)) - a)
    (calibrated_jump hs.power exponents hu.meas hu.wave hu.spectral).2

omit [Nontrivial E] in
theorem wave_nn (s : ℝ) (w : Waves E) : 0 ≤ Dissipation.gradient s w :=
  integral_nonneg (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))

theorem Strip.local_nn (hu : Strip s δ μ T B U V G₀ W₀) (hm : 0 < μ)
    (ht : t ∈ Ioc (0:ℝ) T) (x : E) : 0 ≤ localDensity μ U G₀ (t,x) :=
  div_nonneg (sq_nonneg _) (add_nonneg (hu.path.range _ (Ioc_subset_Icc_self ht) x).1 hm.le)

theorem Strip.local_meas (hu : Strip s δ μ T B U V G₀ W₀) :
    Measurable (localDensity μ U G₀) :=
  (hu.gradient.norm.pow_const _).div (hu.path.meas.add measurable_const)

theorem Strip.combined (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hm : 0 < μ) :
    (fun t => -rate (U t) (V t) (slope μ)) =ᵐ[clock T]
      fun t => δ * localTotal μ U G₀ t + waveTotal s W₀ t := by
  filter_upwards [hu.smooth] with t ht
  obtain ⟨_,_,_,h⟩ := ht
  rw [h.balance hs hm,neg_sub,sub_neg_eq_add,add_comm,waveTotal,localTotal,localCost]
  have he (x : E) : mobility μ (U t x) * ‖G₀ t x‖^2 = localDensity μ U G₀ (t,x) := by
    rw [mobility,localDensity]
    ring
  simp only [he]

theorem Strip.separate (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) :
    Integrable (localTotal μ U G₀) (clock T) ∧ Integrable (waveTotal s W₀) (clock T) := by
  have he := hu.combined hs hm
  have hi : Integrable (fun t => -rate (U t) (V t) (slope μ)) (clock T) :=
    (hu.path.rate_int (regular B hm)).integral_prod_left.neg
  have hm' : AEStronglyMeasurable (localTotal μ U G₀) (clock T) :=
    hu.local_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hl : Integrable (localTotal μ U G₀) (clock T) := by
    apply (hi.const_mul δ⁻¹).mono_nonneg hm'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact integral_nonneg (hu.local_nn hm ht)
    filter_upwards [he] with t ht
    rw [ht,le_inv_mul_iff₀ hd]
    exact le_add_of_nonneg_right (wave_nn _ _)
  refine ⟨hl,(hi.sub (hl.const_mul δ)).congr ?_⟩
  filter_upwards [he] with t ht
  simp only [Pi.sub_apply,ht,add_sub_cancel_left]

#print axioms Smooth.balance
#print axioms Strip.separate

end Entropy

end NonLocalLib.Application.E7Fifth
