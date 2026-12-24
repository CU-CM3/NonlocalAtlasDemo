module

public import NonLocalLib.Application.L1Inverse
public import NonLocalLib.Application.L1Fit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.KernelPerturbation
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.L1.Constrained.Regression

/-!
# L1 · Equivalence of the two regression descriptions

Use the exact continuum kernel as in (3.11). The two coefficient sums
are twice the base and correction kernels. Both the norm budget and the
training objective are expressed using these kernels. We keep the weak
inequality of the optimization problem, separately from the sufficient
strict inequality for a forward solve.
-/

variable {d n N : ℕ} {δ : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Coeffs" => ℕ → ℝ
local notation "Kernel" => E → E → ℝ

def expansion (d n : ℕ) (δ : ℝ) (D : Coeffs) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  correction δ n d D

theorem twice (D : Coeffs) (x y : E) :
    expansion d n δ D x y = 2 * learned d n δ D x y := by
  have h (r : ℝ) : profile n D r = 2 * profile n (fun i => D i/2) r := by
    unfold profile NonLocalLib.Kernel.Quadrature.eval
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold expansion learned correction
  split
  · rw [h]
    ring
  simp

theorem merged (C D : Coeffs) (x y : E) :
    expansion d n δ (C+D) x y =
      2*learned d n δ C x y + 2*learned d n δ D x y := by
  rw [← twice, ← twice]
  unfold expansion correction
  split
  · have h (r : ℝ) := NonLocalLib.Application.L1Fit.expansion n C D 1 r
    simp only [one_smul,one_mul] at h
    rw [h,add_div]
  simp

def row (Ω : Set E) (k : Kernel) (x : E) := ∫ y in Ω, k x y

def peak (Ω : Set E) (k : Kernel) :=
  (eLpNorm (row Ω k) ∞ (volume.restrict Ω)).toReal

def budget (Ω : Set E) (n : ℕ) (δ : ℝ) (D : Coeffs) :=
  (∫ y, |expansion d n δ D 0 y|)/2 + peak Ω (expansion d n δ D)/2

theorem budget_eq (Ω : Set E) (n : ℕ) (δ : ℝ) (D : Coeffs) :
    budget Ω n δ D = mass d n δ D + peak Ω (learned d n δ D) := by
  have r : row Ω (expansion d n δ D) = (2:ℝ) • row Ω (learned d n δ D) := by
    funext x
    simp only [row,Pi.smul_apply,smul_eq_mul,twice,integral_const_mul]
  unfold budget mass peak
  rw [r,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [twice,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),integral_const_mul]
  ring

variable (Ω : Set (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure (volume.restrict Ω)]

theorem peak_valid (hd : 0 < δ) (n : ℕ) (D : Coeffs) :
    ∀ᵐ x ∂volume.restrict Ω, |row Ω (learned d n δ D) x| ≤ peak Ω (learned d n δ D) := by
  let k := learned d n δ D
  obtain ⟨B,r⟩ := base_rows (Ω:=Ω) hd D n
  have m : StronglyMeasurable (row Ω k) :=
    r.measurable.stronglyMeasurable.integral_prod_right'
  have i : MemLp (row Ω k) ∞ (volume.restrict Ω) := by
    refine MemLp.of_bound m.aestronglyMeasurable B ?_
    filter_upwards [r.signed] with x hx
    rw [Real.norm_eq_abs]
    exact hx
  have a : ∀ᵐ x ∂volume.restrict Ω, ‖row Ω k x‖ₑ ≤
      eLpNormEssSup (row Ω k) (volume.restrict Ω) := ae_le_eLpNormEssSup
  filter_upwards [a] with x hx
  have h : ‖row Ω k x‖ₑ ≤ eLpNorm (row Ω k) ∞ (volume.restrict Ω) := by
    rw [eLpNorm_exponent_top m.aestronglyMeasurable]
    exact hx
  simpa only [peak,k,toReal_eNorm,Real.norm_eq_abs] using ENNReal.toReal_mono i.eLpNorm_ne_top h

def action (k : Kernel) (u : E → ℝ) (x : E) :=
  ∫ y in Ω, k x y * (u x - u y)

private theorem entry (hd : 0 < δ) (n : ℕ) (D : Coeffs)
    {u : E → ℝ} (hu : Integrable u (volume.restrict Ω)) (x : E) :
    Integrable (fun y => 2*learned d n δ D x y * (u x - u y)) (volume.restrict Ω) := by
  obtain ⟨H,h⟩ := coeff_limit D n
  have i := (global_row_integrable hd D n x).integrableOn (s := Ω)
  have b (y : E) : ‖2*learned d n δ D x y‖ ≤ 2 * (H / δ^(d+2)) := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (correction_bound hd h d x y) (by norm_num)
  exact ((integrable_const (u x)).sub hu).bdd_mul
    (i.const_mul 2).aestronglyMeasurable (.of_forall b)

theorem sum_action (hd : 0 < δ) (n : ℕ) (C D : Coeffs)
    {u : E → ℝ} (hu : Integrable u (volume.restrict Ω)) :
    action Ω (expansion d n δ (C+D)) u =
      action Ω (fun x y => 2*learned d n δ C x y) u +
      action Ω (fun x y => 2*learned d n δ D x y) u := by
  funext x
  simp only [action,Pi.add_apply,merged,add_mul]
  exact integral_add (entry Ω hd n C hu x) (entry Ω hd n D hu x)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def mse (sample : (E → ℝ) →ₗ[ℝ] Y) (f : Fin N → Y) (g : Fin N → E → ℝ) :=
  (N:ℝ)⁻¹ * ∑ i, ‖sample (g i) - f i‖^2

def feasible (n : ℕ) (δ : ℝ) (κ : Coeffs → ℝ) (x : Coeffs × Coeffs) :=
  (∀ i ≤ n, 0 ≤ x.1 i) ∧ budget Ω n δ x.2 ≤ 1 / (2*κ x.1)

def loss (n : ℕ) (δ : ℝ) (u : Fin N → E → ℝ) (f : Fin N → Y)
    (sample : (E → ℝ) →ₗ[ℝ] Y) (x : Coeffs × Coeffs) :=
  mse sample f (fun i => action Ω (expansion d n δ (x.1+x.2)) (u i))

def physical (n : ℕ) (δ : ℝ) (κ : Coeffs → ℝ) (x : Coeffs × Coeffs) :=
  (∀ i ≤ n, 0 ≤ x.1 i) ∧
    mass d n δ x.2 + peak Ω (learned d n δ x.2) ≤ 1 / (2*κ x.1)

def splitLoss (n : ℕ) (δ : ℝ) (u : Fin N → E → ℝ) (f : Fin N → Y)
    (sample : (E → ℝ) →ₗ[ℝ] Y) (x : Coeffs × Coeffs) :=
  (N:ℝ)⁻¹ * ∑ i, ‖sample (action Ω (fun a b => 2*learned d n δ x.1 a b) (u i)) +
    sample (action Ω (fun a b => 2*learned d n δ x.2 a b) (u i)) - f i‖^2

-- claim: L1-result-2@2
/-- Equations (3.11)–(3.14). Both formulations have the same objective
and feasible set, hence exactly the same minimizers. κ is the supplied
base constant from (3.4). No attainment assumption or solver is needed. -/
theorem regression (hd : 0 < δ) (n : ℕ) (κ : Coeffs → ℝ)
    (u : Fin N → E → ℝ) (f : Fin N → Y) (sample : (E → ℝ) →ₗ[ℝ] Y)
    (hu : ∀ i, Integrable (u i) (volume.restrict Ω)) (x : Coeffs × Coeffs) :
    (∀ a b, expansion d n δ (x.1+x.2) a b =
      2*learned d n δ x.1 a b + 2*learned d n δ x.2 a b) ∧
    (feasible Ω n δ κ x → ∀ a b, 0 ≤ learned d n δ x.1 a b) ∧
    budget Ω n δ x.2 = mass d n δ x.2 + peak Ω (learned d n δ x.2) ∧
    Rows (volume.restrict Ω) (learned d n δ x.2) (mass d n δ x.2)
      (peak Ω (learned d n δ x.2)) ∧
    loss Ω n δ u f sample = splitLoss Ω n δ u f sample ∧
    (feasible Ω n δ κ x ∧ IsMinOn (loss Ω n δ u f sample) {y | feasible Ω n δ κ y} x ↔
      physical Ω n δ κ x ∧ IsMinOn (splitLoss Ω n δ u f sample) {y | physical Ω n δ κ y} x) := by
  have he : loss Ω n δ u f sample = splitLoss Ω n δ u f sample := by
    funext y
    unfold loss splitLoss mse
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_action Ω hd n y.1 y.2 (hu i),map_add]
  refine ⟨merged x.1 x.2, fun h => positive_profile hd h.1, budget_eq Ω n δ x.2,
    radial_row hd x.2 (peak_valid Ω hd n x.2), he, ?_⟩
  simp only [he,feasible,physical,budget_eq]

#print axioms regression

end NonLocalLib.Application.L1.Constrained.Regression

end
