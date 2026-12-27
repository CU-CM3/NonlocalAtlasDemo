module

public import NonLocalLib.Application.C9DirichletPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail control for compact tests of a Riesz potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem far [NeZero n] (hs : 0 < s) {x y z : X}
    (hy : y ∈ closedBall z r) (hx : x ∉ closedBall z (2*r)) :
    C10.Inversion.riesz s (y-x) ≤ 2^((n:ℝ)-1+s) * C10.Inversion.riesz s (z-x) := by
  rw [mem_closedBall,dist_comm] at hy
  rw [mem_closedBall,dist_comm,not_le] at hx
  have h : 0 < dist z x := by linarith [dist_nonneg (x:=z) (y:=y)]
  have h1 : ‖z-x‖/2 ≤ ‖y-x‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    linarith [dist_triangle z y x]
  have hn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  rw [dist_eq_norm] at h
  unfold C10.Inversion.riesz
  refine (Real.rpow_le_rpow_of_nonpos (half_pos h) h1 (show 1-(n:ℝ)-s ≤ 0 by linarith)).trans_eq ?_
  rw [Real.div_rpow h.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show -(1-(n:ℝ)-s) = (n:ℝ)-1+s by ring,mul_comm]

theorem Admits.weighted_int [NeZero n] (hs : 0 < s) (hl : s < 1)
    {U : Field n} (hp : Admits s U)
    (hd : Continuous v) (hk : HasCompactSupport v) :
    Integrable (Function.uncurry (weighted s v U)) (volume.prod volume) := by
  obtain ⟨z,hz⟩ := hp.exists
  obtain ⟨r,hr⟩ := hk.isCompact.isBounded.subset_closedBall z
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hd
  let K := closedBall z (2*r)
  have hi : Integrable (K.indicator U) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (((Lp.memLp U).locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall _ _))
  have hv := hd.integrable_of_hasCompactSupport (μ:=volume) hk
  let c := (2:ℝ)^((n:ℝ)-1+s)
  have hc : 0 ≤ c := by unfold c; positivity
  have hw := weightedInt hs hl hi hd.measurable hv hB
  have hm : Measurable (Function.uncurry (weighted s v U)) := by
    have hf := (Lp.stronglyMeasurable U).measurable
    unfold Function.uncurry weighted C10.Inversion.riesz
    fun_prop
  apply (hw.norm.add ((hz.norm.mul_prod hv.norm).const_mul c)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  obtain ⟨x,y⟩ := p
  change ‖weighted s v U x y‖ ≤ ‖weighted s v (K.indicator U) x y‖ +
    c * (‖C10.Inversion.riesz s (z-x) • U x‖ * ‖v y‖)
  unfold weighted
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
  by_cases hy : v y = 0
  · simp [hy]
  simp only [norm_smul,Real.norm_of_nonneg (rieszPos _ _)]
  calc
    _ ≤ ‖v y‖ * (c * C10.Inversion.riesz s (z-x) * ‖U x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (far hs (hr (subset_tsupport _ hy)) hx) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end NonLocalLib.Application.C9.Dirichlet
