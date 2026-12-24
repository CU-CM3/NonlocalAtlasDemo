module

public import NonLocalLib.Application.N3EnergyPhysical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Comparison by an absolutely integrable interior difference

Tao, Tian and Du (2017), pp. 289–292. This branch concerns
ordinary pointwise rows only. If the absolute difference is
integrable with the kernel on Ω × Ω, comparison needs neither a weak
solution assumption nor any continuity or boundedness of the
nonlocal field.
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

variable {k : ℝ → ℝ≥0} {w : ℝ → ℝ} {c : ℝ}

def interaction (k : ℝ → ℝ≥0) (w : ℝ → ℝ) (x y : ℝ) :=
  2*(k |y-x| : ℝ)*(w x-w y)

/-- Interior differences are absolutely integrable with the
kernel weight. The unknown itself need not be bounded. -/
structure Absolute (k : ℝ → ℝ≥0) (w : ℝ → ℝ) : Prop where
  meas : AEMeasurable w μ
  finite : Integrable (uncurry (interaction k w)) (Measure.prod μ μ)

def clippedPair (k : ℝ → ℝ≥0) (w : ℝ → ℝ) (x y : ℝ) :=
  clip (w x) * interaction k w x y

theorem measurable_clip : Measurable clip := by unfold clip;fun_prop

theorem Absolute.test_integrable (h : Absolute k w) :
    Integrable (uncurry (clippedPair k w)) (Measure.prod μ μ) := by
  have m : AEMeasurable (fun t : ℝ × ℝ => clip (w t.1)) (Measure.prod μ μ) :=
    measurable_clip.comp_aemeasurable
      (h.meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine h.finite.norm.mono' (m.aestronglyMeasurable.mul h.finite.aestronglyMeasurable) ?_
  filter_upwards with t
  change ‖clip (w t.1) * interaction k w t.1 t.2‖ ≤ ‖interaction k w t.1 t.2‖
  rw [norm_mul,Real.norm_of_nonneg (clip_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (clip_le _)

theorem clip_sum (k : ℝ → ℝ≥0) (w : ℝ → ℝ) (x y : ℝ) :
    0 ≤ clippedPair k w x y + clippedPair k w y x := by
  have a : 0 ≤ (clip (w x)-clip (w y)) * (w x-w y) := by
    rcases le_total (w x) (w y) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (clip_mono h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (clip_mono h)) (sub_nonneg.mpr h)
  unfold clippedPair interaction
  rw [abs_sub_comm x y]
  exact (mul_nonneg (by positivity : 0 ≤ 2*(k |y-x| : ℝ)) a).trans_eq (by ring)

theorem Absolute.nonneg (h : Absolute k w) :
    0 ≤ ∫ x in J, ∫ y in J, clippedPair k w x y := by
  let G := clippedPair k w
  have i := h.test_integrable
  have j : Integrable (uncurry (fun x y => G y x)) (Measure.prod μ μ) := i.swap
  have a : 0 ≤ ∫ t, G t.1 t.2 + G t.2 t.1 ∂Measure.prod μ μ :=
    integral_nonneg (fun _ => clip_sum _ _ _ _)
  have e : (∫ t, G t.2 t.1 ∂Measure.prod μ μ) = ∫ t, G t.1 t.2 ∂Measure.prod μ μ := by
    exact (integral_integral (f := fun x y => G y x) j).symm.trans
      ((integral_integral_swap (f := G) i).symm.trans (integral_integral (f := G) i))
  have i' : Integrable (fun t : ℝ × ℝ => G t.1 t.2) (Measure.prod μ μ) := i
  have j' : Integrable (fun t : ℝ × ℝ => G t.2 t.1) (Measure.prod μ μ) := j
  rw [integral_add i' j',e] at a
  apply le_trans _ (integral_integral (f := G) i).symm.le
  linarith only [a]

#print axioms Absolute.nonneg

end NonLocalLib.Application.N3.Mixed
