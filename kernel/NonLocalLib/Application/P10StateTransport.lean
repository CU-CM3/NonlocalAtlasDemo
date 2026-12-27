module

public import NonLocalLib.Application.P10StateCut
public import NonLocalLib.Application.P10FurtherPairFlow
public import NonLocalLib.Application.P10Reconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-scale transfer through the time-dependent propagator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)

variable [CompleteSpace V] [CompleteSpace V'] [CompleteSpace Z] [CompleteSpace U']
    {a : ℕ → ℝ → V} {u : ℝ → Z}


omit [CompleteSpace Z] [CompleteSpace U'] [CompleteSpace V'] in
theorem Consistent.flow [CompleteSpace U] (A : Consistent R)
    (s : ℝ) (hs : 0 ≤ s) (z : U) :
    Tendsto (fun n => prop (A.micro n) s (R.sample n z) - R.sample n (prop A.regular s z))
      atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := A.uniform
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact P10Reconstruction.firstReconstruction (A := A.micro) (R := R.sample)
    (B := A.regular) (b := 0) (x := z)
    (u := fun r => prop A.regular r z)
    (U := fun n r => prop (A.micro n) r (R.sample n z))
    hc R.contract A.strong (prop_solve _ z) (fun n => by
      simp only [Function.comp_def,Pi.zero_apply,map_zero]
      exact prop_solve _ _) (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩)

theorem WeakPath.through (h : WeakPath D t a u) (A : Entry D)
    {s : ℝ} (hs : s ∈ Icc 0 t) {r : ℝ} (hr : 0 ≤ r) (z : U') :
    Tendsto (fun n => D.bulk (prop (A.direct.micro n) r (a n s)) (T.sample n z)) atTop
      (𝓝 (D.limit (prop A.direct.effective r (u s)) z)) := by
  obtain ⟨c,hc⟩ := h.uniform
  rw [prop_dual _ _ _ A.limit_adjoint]
  have h₁ := shift_pairing (f := fun n => D.bulk (a n s)) ⟨c,fun n => hc n s hs⟩
    (A.dual.flow r hr z) (h.tests _ hs _)
  exact h₁.congr' (Eventually.of_forall fun n =>
    (prop_dual _ _ _ (A.adjoint n) _ _ _).symm)

omit [CompleteSpace Z] [CompleteSpace U'] in
theorem through_bound (A : Entry D) {c k : ℝ} (hc : 0 ≤ c)
    (hk : ∀ n, ‖A.dual.micro n‖ ≤ k) (n : ℕ) {v : V} (hv : ‖D.bulk v‖ ≤ c)
    {s : ℝ} (hs : s ∈ Icc 0 t) (z : V') :
    ‖D.bulk (prop (A.direct.micro n) s v) z‖ ≤ c * (Real.exp (k*t) * ‖z‖) := by
  rw [prop_dual _ _ _ (A.adjoint n)]
  apply ((D.bulk _).le_of_opNorm_le hv _).trans
  exact mul_le_mul_of_nonneg_left ((prop_bound (hk n) hs.1 _).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 ((norm_nonneg _).trans (hk n)))) (norm_nonneg _))) hc

omit [CompleteSpace Z] [CompleteSpace U'] [CompleteSpace V'] in
theorem response_pair (A : V →L[ℝ] V) {v : ℝ → V} (hv : ContinuousOn v (Icc 0 t))
    {s : ℝ} (hs : s ∈ Icc 0 t) (B : V →L[ℝ] V' →L[ℝ] ℝ) (z : V') :
    B (response A v 0 s) z = ∫ r in Icc 0 s, B (prop A (s-r) (v r)) z := by
  rw [duhamel _ hv 0 hs,map_zero,zero_add,intervalIntegral.integral_of_le hs.1,
    ← integral_Icc_eq_integral_Ioc]
  have h₁ : ContinuousOn (fun r => prop A (s-r) (v r)) (Icc 0 s) :=
    ((prop_continuous _).comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
      (hv.mono (Icc_subset_Icc_right hs.2))
  exact ((B.flip z).integral_comp_comm (h₁.integrableOn_compact isCompact_Icc)).symm

end NonLocalLib.Application.P10.Periodic.State
