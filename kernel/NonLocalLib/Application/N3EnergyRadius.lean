module

public import NonLocalLib.Application.N3EnergyFar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Two consequences of the unit second moment

Short displacements can carry arbitrarily little second
moment. The remaining displacements have finite mass and
give a uniformly positive coefficient in the mixed row.
The complete kernel need not have a finite first moment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {q : ℝ → ℝ≥0} {r x δ : ℝ}

def nearMass (q : ℝ → ℝ≥0) (r : ℝ) :=
  ∫ s in Iio r, s^2 ∂increments q

theorem near_small (p : Radial q δ) :
    Tendsto (nearMass q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let G (r : ℝ) := (Iio r).indicator (fun t => t^2)
  have e (r : ℝ) : nearMass q r = ∫ s, G r s ∂increments q :=
    (integral_indicator measurableSet_Iio).symm
  simp_rw [show nearMass q = (fun r => ∫ s, G r s ∂increments q) from funext e]
  have z : (∫ _ : ℝ, (0:ℝ) ∂increments q) = 0 := integral_zero _ _
  conv_rhs => rw [← z]
  apply tendsto_integral_filter_of_dominated_convergence (fun s => s^2)
    (Eventually.of_forall fun r => (p.horizon.finite.indicator measurableSet_Iio).aestronglyMeasurable)
    _ p.horizon.finite
  · filter_upwards [p.horizon.range] with s hs
    rcases hs.1.eq_or_lt with h|h
    · simp [← h,indicator_apply]
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with t ht
    exact (indicator_of_notMem (show s ∉ Iio t from not_lt.mpr (le_of_lt ht)) _).symm
  · filter_upwards with t
    filter_upwards with s
    by_cases h : s ∈ Iio t
    · rw [indicator_of_mem h,Real.norm_of_nonneg (sq_nonneg _)]
    rw [indicator_of_notMem h,norm_zero]
    exact sq_nonneg _

theorem far_finite (p : Radial q δ) (hr : 0 < r) :
    IntegrableOn (fun _ => (1:ℝ)) (Ici r) (increments q) := by
  have i : IntegrableOn (fun s => s^2) (Ici r) (increments q) := p.horizon.finite.integrableOn
  apply (i.div_const (r^2)).mono' aestronglyMeasurable_const
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [norm_one]
  exact (one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hs 2)

theorem coefficient_lower (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (hx : x ∈ J) (hd : δ ≤ 1) (small : nearMass q r ≤ 1/2) :
    1/2 ≤ coefficient δ q r x := by
  obtain ⟨i,e⟩ := far_formula p mono hr hx (v := fun _ => 0) (integrableOn_zero) 1
  have a : farValue δ q r (fun _ => 0) x = 0 := by simp [farValue,averaged]
  rw [a,mul_one,sub_zero] at e
  have b : (∫ s in Ici r, s^2 ∂increments q) = 1-nearMass q r := by
    rw [← compl_Iio,setIntegral_compl measurableSet_Iio p.horizon.finite,p.horizon.unit]
    rfl
  rw [← e]
  apply le_trans (show 1/2 ≤ ∫ s in Ici r, s^2 ∂increments q by linarith only [b,small])
  apply integral_mono_ae p.horizon.finite.integrableOn i
  filter_upwards [p.horizon.range.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
  have a := pow_le_one₀ hs.1 (hs.2.trans hd) (n := 2)
  unfold travel
  split <;> linarith

#print axioms near_small
#print axioms coefficient_lower

end NonLocalLib.Application.N3.Mixed
