module

public import NonLocalLib.Kernel.BarrierStep
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# S08 and S09 · Local moments of a corrected Neumann row

The coordinates are tangential and outward normal increments at the
nearest boundary point. The depth is b, and F is minus the first normal
moment. The corrected second normal mode is n² − 2bn. Expanding in
this mode leaves a small first derivative at a homogeneous boundary.
All moment tests are geometric and independent of the solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S08.Moments
open NonLocalLib.Kernel NonLocalLib.Kernel.Boundary MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X]

structure Frame (X : Type*) where
  p : X → ℝ
  n : X → ℝ
  b : ℝ
  F : ℝ

def fourth (z : Frame X) (y : X) := (z.p y ^ 2 + z.n y ^ 2) ^ 2

def mode (z : Frame X) (i : Fin 8) (y : X) : ℝ :=
  match i.val with
  | 0 => z.p y
  | 1 => z.p y ^ 2
  | 2 => z.n y ^ 2 - 2 * z.b * z.n y
  | 3 => z.p y * z.n y
  | 4 => z.p y ^ 3
  | 5 => z.p y ^ 2 * z.n y
  | 6 => z.p y * z.n y ^ 2
  | _ => z.n y ^ 3

def ideal (q : ℝ) (i : Fin 8) :=
  (if i = 1 then 2*q else 0) + (if i = 2 then 2*q else 0)

def weight (z : Frame X) (δ : ℝ) := δ^2 * (1+z.F)

structure Stencil (μ : Measure X) (z : Frame X) (q δ B : ℝ) : Prop where
  depth : z.b ∈ Icc 0 δ
  sign : 0 ≤ z.F
  bounds : q ∈ Icc (1/2) 2
  n_int : Integrable z.n μ
  first : (∫ y, z.n y ∂μ) = -z.F
  mode_int : ∀ i, Integrable (mode z i) μ
  moments : ∀ i, |(∫ y, mode z i y ∂μ) - ideal q i| ≤ B * weight z δ
  fourth_int : Integrable (fourth z) μ
  fourth_le : (∫ y, fourth z y ∂μ) ≤ B * weight z δ

def poly (z : Frame X) (c : Fin 8 → ℝ) (d : ℝ) (y : X) :=
  d * z.n y + ∑ i, c i * mode z i y

variable {μ : Measure X} {z : Frame X} {q δ B A d : ℝ} {c : Fin 8 → ℝ}

lemma approx_modes (h : Stencil μ z q δ B) (ha : 0 ≤ A) (hc : ∀ i, |c i| ≤ A) :
    |(∑ i, c i * (∫ y, mode z i y ∂μ)) - 2*q*(c 1 + c 2)| ≤ 8 * (A * (B * weight z δ)) := by
  have eq : (∑ i, c i * ideal q i) = 2*q*(c 1+c 2) := by
    simp only [ideal, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
    simp [mul_comm]
  rw [← eq, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin 8, A * (B * weight z δ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hc i) (h.moments i) (abs_nonneg _) ha
    _ = _ := by simp

lemma average_bound (h : Stencil μ z q δ B) (ha : 0 ≤ A) (hc : ∀ i, |c i| ≤ A)
    {inc : X → ℝ} (hi : Integrable inc μ)
    (rem : ∀ᵐ y ∂μ, |inc y - poly z c d y| ≤ A * fourth z y) :
    |(∫ y, inc y ∂μ) - (2*q*(c 1 + c 2) - d*z.F)| ≤ 9*A*B*weight z δ := by
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 8)), Integrable (fun y => c i * mode z i y) μ :=
    fun i _ => (h.mode_int i).const_mul _
  have hs : Integrable (fun y => ∑ i, c i * mode z i y) μ := integrable_finsetSum _ hf
  have hp : Integrable (poly z c d) μ := (h.n_int.const_mul _).add hs
  have he : (∫ y, poly z c d y ∂μ) = d * -z.F + ∑ i, c i * (∫ y, mode z i y ∂μ) := by
    unfold poly
    rw [integral_add (h.n_int.const_mul _) hs, integral_const_mul, h.first, integral_finsetSum _ hf]
    simp_rw [integral_const_mul]
  have r : |(∫ y, inc y ∂μ) - ∫ y, poly z c d y ∂μ| ≤ A * (B * weight z δ) := by
    rw [← integral_sub hi hp]
    apply abs_integral_le_integral_abs.trans
    apply le_trans (integral_mono_ae (hi.sub hp).abs (h.fourth_int.const_mul A) rem)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.fourth_le ha
  rw [he] at r
  have j := approx_modes h ha hc
  rw [abs_le] at r j ⊢
  constructor <;> linarith

/-- A one-dimensional Taylor estimate requiring only the oscillation
of the derivative relative to a prescribed slope. -/
lemma segment {a b c M : ℝ} {u v : ℝ → ℝ}
    (hab : a ≤ b) (der : ∀ r ∈ Icc a b, HasDerivWithinAt u (v r) (Icc a b) r)
    (osc : ∀ r ∈ Icc a b, |v r - c| ≤ M) :
    |u b - u a - (b-a)*c| ≤ M * (b-a) := by
  have h : ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun x => u x - x*c) (v r - c) (Icc a b) r := by
    intro r hr
    have step := (der r hr).sub (((hasDerivAt_id' r).mul_const c).hasDerivWithinAt)
    rw [one_mul] at step
    exact step
  have bd : ∀ r ∈ Ico a b, ‖v r - c‖ ≤ M :=
    fun r hr => by rw [Real.norm_eq_abs]; exact osc r (Ico_subset_Icc_self hr)
  have z := norm_image_sub_le_of_norm_deriv_le_segment' h bd b (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs] at z
  rwa [show u b - u a - (b-a)*c = (u b - b*c) - (u a - a*c) by ring]

end NonLocalLib.Application.S08.Moments
