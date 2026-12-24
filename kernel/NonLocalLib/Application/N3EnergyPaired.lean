module

public import NonLocalLib.Application.N3EnergyLoad
public import NonLocalLib.Application.N3EnergyClip
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Weak testing of the mixed load

Tao, Tian and Du (2017), equations (25) and (30).
Absolute integrability of the paired correction allows
Fubini. The test need only be square integrable.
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

variable {δ a M : ℝ} {k : ℝ → ℝ≥0} {f η : ℝ → ℝ}

def sourcePair (a : ℝ) (f η : ℝ → ℝ) (s : ℝ) :=
  ∫ x in J, η x * forcing a f x s

theorem paired_body (p : Radial k δ) (hd : 0 < δ)
    (h : a = 0 ∨ MomentOne k) (m : Measurable f) (b : ∀ y, |f y| ≤ M)
    (he : Square η) :
    (∀ᵐ s ∂increments k, Integrable (fun x => η x * forcing a f x s) μ) ∧
    Integrable (sourcePair a f η) (increments k) ∧
    (∫ s, sourcePair a f η s ∂increments k) = ∫ x in J, η x * load δ k a f x := by
  let : SigmaFinite (increments k) := by unfold increments;infer_instance
  have i : Integrable η μ := he.on_finite measure_Ioo_lt_top.ne
  have m' := (he.measurable.comp measurable_fst).mul (forcing_measurable a m)
  have j : Integrable (fun t : ℝ × ℝ => η t.1 * forcing a f t.1 t.2)
      (Measure.prod μ (increments k)) := by
    apply (i.norm.mul_prod (forcing_integrable p h M)).mono' m'.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)),
      Measure.quasiMeasurePreserving_snd.ae p.horizon.range] with t hx hs
    rw [Pi.mul_apply,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact forcing_bound a b hx.1.le hs.1
  refine ⟨j.prod_left_ae,j.integral_prod_right,?_⟩
  unfold sourcePair
  rw [← integral_integral_swap (f := fun x s => η x * forcing a f x s) j]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [integral_const_mul,(load_integral p hd hx h m b).2]

theorem paired_load (p : Radial k δ) (hd : 0 < δ)
    (h : a = 0 ∨ MomentOne k) (cont : ContinuousOn f (body δ))
    (he : Square η) :
    (∀ᵐ s ∂increments k, Integrable (fun x => η x * forcing a (restrictBody δ f) x s) μ) ∧
    Integrable (sourcePair a (restrictBody δ f) η) (increments k) ∧
    (∫ s, sourcePair a (restrictBody δ f) η s ∂increments k) =
      ∫ x in J, η x * load δ k a f x := by
  have m : Measurable (restrictBody δ f) :=
    cont.measurable_piecewise continuous_zero.continuousOn (body_meas δ)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have bound (x : ℝ) : |restrictBody δ f x| ≤ max B 0 := by
    by_cases hx : x ∈ body δ
    · rw [restrict_val _ hx,← Real.norm_eq_abs]
      exact (hB x hx).trans (le_max_left _ _)
    rw [restrictBody,indicator_of_notMem hx,abs_zero]
    exact le_max_right _ _
  obtain ⟨i,j,e⟩ := paired_body p hd h m bound he
  refine ⟨i,j,e.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [load_restrict δ k f a (left_subset hd (Ioo_subset_Ico_self hx))]

#print axioms paired_load

end NonLocalLib.Application.N3.Mixed
