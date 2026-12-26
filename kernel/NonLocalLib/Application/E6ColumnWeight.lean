module

public import NonLocalLib.Application.E5HarmonicSamples
public import NonLocalLib.Application.E5PhysicalGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Weighted one-dimensional energies of extension profiles
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

def weight (σ y : ℝ) := Real.sqrt (y^(1-σ))

def slot (σ : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℂ := ((weight σ y*u y:ℝ) : ℂ)

abbrev Ray := Lp ℂ 2 vertical
abbrev Fiber := WithLp 2 (Ray × Ray)

theorem slot_meas (σ : ℝ) (hu : Continuous u) : Measurable (slot σ u) :=
  Complex.continuous_ofReal.measurable.comp
    ((measurable_id.pow_const (1-σ)).sqrt.mul hu.measurable)

theorem weighted_int (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Continuous u)
    (hk : HasCompactSupport u) : Integrable (fun y => y^(1-σ)*u y) vertical := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hu
  let D := max R 1
  have hd : 0 ≤ D := le_trans zero_le_one (le_max_right _ _)
  have h₁ : IntegrableOn (fun y : ℝ => y^(1-σ)) (Ioc 0 D) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hσ.2]))
  have h₂ := ((integrable_indicator_iff measurableSet_Ioc).mpr (h₁.mul_const C)).restrict
    (s := Ioi 0)
  apply h₂.mono' ((measurable_id.pow_const (1-σ)).mul hu.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  simp only [Pi.mul_apply,id_eq]
  by_cases h : y ≤ D
  · rw [indicator_of_mem (show y ∈ Ioc 0 D from ⟨hy,h⟩),norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
    exact mul_le_mul_of_nonneg_left (hC y) (Real.rpow_nonneg hy'.le _)
  have hz : u y = 0 := by
    by_contra hn
    have hh := hR (subset_tsupport u hn)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg hy'.le] at hh
    exact h (hh.trans (le_max_left _ _))
  rw [indicator_of_notMem (show y ∉ Ioc 0 D from fun e => h e.2),hz,mul_zero,norm_zero]

theorem slot_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Continuous u)
    (hk : HasCompactSupport u) : MemLp (slot σ u) 2 vertical := by
  rw [memLp_two_iff_integrable_sq_norm (slot_meas σ hu).aestronglyMeasurable]
  apply (weighted_int hσ (hu.mul hu) (hk.mul_right (f' := u))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [Pi.mul_apply,slot,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,weight]
  rw [Real.sq_sqrt (Real.rpow_nonneg (le_of_lt hy) _),sq]

def ray (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Continuous u) (hk : HasCompactSupport u) : Ray :=
  (slot_mem hσ hu hk).toLp _

def column (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) : Fiber :=
  WithLp.toLp 2 (ray hσ p.smooth.continuous p.compact,
    ray hσ (p.smooth.continuous_deriv le_rfl) p.compact.deriv)

#print axioms slot_mem

end Column

end NonLocalLib.Application.E6Continue
