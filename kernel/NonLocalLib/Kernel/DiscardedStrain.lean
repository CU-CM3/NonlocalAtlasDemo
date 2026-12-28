module

public import NonLocalLib.Kernel.SmallStrain
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Force errors on discarded bonds

The force has bounded quadratic integral; its contribution on the
shrinking exceptional set is handled independently of linearization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondLimit

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local notation "Z" => Lp ℝ 2 μ

omit [IsFiniteMeasure μ] in
theorem scalarSquare (P : Z) : (∫ x, (P x)^2 ∂μ) = ‖P‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem strainError {F V W : Z} {s : X → ℝ} {a : ℝ → ℝ} {B τ δ : ℝ} {D : Set X}
    (ht : 0 < τ) (hd : MeasurableSet D)
    (small : ∀ h ∈ Icc 0 δ, ∀ r : ℝ, |a (h*r^2)*r - a 0*r| ≤ τ * (1 + r^2))
    (scale : ∀ᵐ x ∂μ, s x ∈ Icc 0 δ)
    (test : ∀ᵐ x ∂μ, |W x| ≤ B)
    (law : ∀ᵐ x ∂μ, (x ∈ D → V x = 0) ∧ (x ∉ D → F x = a (s x*(V x)^2)*V x)) :
    |⟪F,W⟫ - a 0 * ⟪V,W⟫| ≤
      (τ * (μ.real univ + ‖V‖^2 + ‖F‖^2) + μ.real D * τ⁻¹) * B := by
  have v := (Lp.memLp V).integrable_sq
  have f := (Lp.memLp F).integrable_sq
  have i : Integrable (fun x => τ * (1 + (V x)^2 + (F x)^2)) μ :=
    (((integrable_const (μ := μ) (1:ℝ)).add v).add f).const_mul _
  have j : Integrable (D.indicator (fun _ => τ⁻¹)) μ :=
    (integrable_const _).indicator hd
  have k : Integrable (fun x => (τ * (1 + (V x)^2 + (F x)^2) +
      D.indicator (fun _ => τ⁻¹) x) * B) μ := (i.add j).mul_const _
  rw [L2.inner_def,L2.inner_def,← integral_const_mul,
    ← integral_sub (L2.integrable_inner (𝕜 := ℝ) F W) ((L2.integrable_inner (𝕜 := ℝ) V W).const_mul _)]
  apply abs_integral_le_integral_abs.trans
  have r : Integrable (fun x => 1 + (V x)^2) μ := (integrable_const (1:ℝ)).add v
  have e : (∫ x, (τ * (1 + (V x)^2 + (F x)^2) + D.indicator (fun _ => τ⁻¹) x)*B ∂μ) =
      (τ * (μ.real univ + ‖V‖^2 + ‖F‖^2) + μ.real D * τ⁻¹) * B := by
    rw [integral_mul_const,integral_add i j,integral_const_mul,
      integral_add r f, integral_add (integrable_const _) v,
      scalarSquare, scalarSquare,integral_const,integral_indicator hd,setIntegral_const]
    simp
  rw [← e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) k ?_
  filter_upwards [scale,test,law] with x hs hw h
  simp only [Real.inner_apply]
  rw [show F x * W x - a 0 * (V x * W x) = (F x - a 0 * V x) * W x by ring,abs_mul]
  refine mul_le_mul ?_ hw (abs_nonneg _) (add_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => by positivity) _))
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,h.1 hx,mul_zero,sub_zero]
    have A : |F x| ≤ τ * (F x)^2 + τ⁻¹ := by
      rcases le_total |F x| τ⁻¹ with m|m
      · exact m.trans (le_add_of_nonneg_left (by positivity))
      · have l : 1 ≤ τ * |F x| := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ ht).mp m
        have z := mul_le_mul_of_nonneg_right l (abs_nonneg (F x))
        rw [one_mul,mul_assoc,← sq,sq_abs] at z
        exact z.trans (le_add_of_nonneg_right (by positivity))
    linarith
  · rw [indicator_of_notMem hx,h.2 hx]
    rw [add_zero]
    exact (small _ hs (V x)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) ht.le)

#print axioms scalarSquare
#print axioms strainError
end NonLocalLib.Kernel.BondLimit
