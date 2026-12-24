module

public import NonLocalLib.Application.N3EnergyRadius
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The far part of a weak mixed row

At positive distance from the singularity the kernel
has finite mass. Interchanging the displacement and base
integrals then gives the continuous coefficient and the
continuous average of the measurable solution.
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

variable {k v η : ℝ → ℝ} {q : ℝ → ℝ≥0} {M r δ : ℝ}

theorem ZeroTest.body_eq (hd : 0 < δ) (hv : ZeroTest δ k v) :
    restrictBody δ v = v := by
  funext x
  by_cases h : x ∈ body δ
  · exact restrict_val v h
  rw [restrictBody,indicator_of_notMem h,hv.zero x (fun hx => h (left_subset hd hx))]

theorem far_pair_integrable (p : Radial q δ) (hr : 0 < r)
    (hv : Square v) (bound : ∀ x, |v x| ≤ M) (he : Square η) :
    Integrable (fun t : ℝ × ℝ => η t.1 * HalfRow.jump v t.1 t.2)
      (Measure.prod μ ((increments q).restrict (Ici r))) := by
  let : SigmaFinite (increments q) := by unfold increments;infer_instance
  have h := hv.measurable
  have e := he.measurable
  have m : Measurable (fun t : ℝ × ℝ => η t.1 * HalfRow.jump v t.1 t.2) := by
    unfold HalfRow.jump
    exact Measurable.mul (by fun_prop) (Measurable.add (by fun_prop)
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop)
        measurable_const))
  have i : Integrable η μ := he.on_finite measure_Ioo_lt_top.ne
  apply (i.norm.mul_prod ((far_finite p hr).const_mul (4*M))).mono' m.aestronglyMeasurable
  filter_upwards with t
  rw [norm_mul,mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  have b (x y : ℝ) : |v x-v y| ≤ M+M :=
    (abs_sub _ _).trans (add_le_add (bound x) (bound y))
  unfold HalfRow.jump
  split
  · exact (abs_add_le _ _).trans ((add_le_add (b _ _) (b _ _)).trans_eq (by ring))
  rw [add_zero]
  have hM := (abs_nonneg _).trans (bound 0)
  exact (b _ _).trans (by linarith)

theorem far_pair (p : Radial q δ) (mono : AntitoneOn q (Ioi 0)) (hr : 0 < r)
    (hd : 0 < δ) (hv : ZeroTest δ k v) (bound : ∀ x, |v x| ≤ M) (he : ZeroTest δ k η) :
    Integrable (fun x => η x * (coefficient δ q r x * v x - farValue δ q r v x)) μ ∧
    (∫ s in Ici r, bond δ v η s ∂increments q) =
      ∫ x in J, η x * (coefficient δ q r x * v x - farValue δ q r v x) := by
  let : SigmaFinite (increments q) := by unfold increments;infer_instance
  let W (x s : ℝ) := η x * HalfRow.jump v x s
  have i : Integrable (uncurry W) (Measure.prod μ ((increments q).restrict (Ici r))) :=
    far_pair_integrable p hr hv.square bound he.square
  have vi : IntegrableOn v (body δ) := hv.square.on_finite measure_Icc_lt_top.ne
  have e : (fun x => ∫ s in Ici r, W x s ∂increments q) =ᵐ[μ]
      fun x => η x * (coefficient δ q r x * v x - farValue δ q r v x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold W
    rw [integral_const_mul]
    exact congrArg (η x * ·) (far_formula p mono hr hx vi (v x)).2
  refine ⟨i.integral_prod_left.congr e,?_⟩
  rw [← integral_congr_ae e,integral_integral_swap (f := W) i]
  apply integral_congr_ae
  filter_upwards [p.horizon.range.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
  have j : Square (restrictBody δ v) := by rw [hv.body_eq hd];exact hv.square
  have a := (jump_formula hd hs j he).2
  rw [hv.body_eq hd] at a
  exact a

#print axioms far_pair

end NonLocalLib.Application.N3.Mixed
