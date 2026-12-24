module

public import NonLocalLib.Application.E5Evolution
public import NonLocalLib.Kernel.ImplicitEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E6 · The natural test space of the jump resolvent

Take the pressure and each test in L^(1+1/m) as well as the homogeneous
jump energy space. On the whole space this rules out nonzero constant
tests, which would otherwise force mass conservation even below the
critical exponent. The comparison tests still belong to this space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Jump
open MeasureTheory Filter Real E5Tests
open NonLocalLib.Kernel ImplicitFlow OrderGap
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {u v w f g : X → ℝ} {m h C : ℝ} {G F : Energy κ}

def q (m : ℝ) := 1 + m⁻¹
def Trace (μ : Measure X) (m : ℝ) (v : X → ℝ) : Prop :=
  Integrable (fun x => |v x|^(q m)) μ

theorem q_pos (hm : 0 < m) : 0 < q m := by unfold q; positivity

theorem Trace.dominated (hv : Trace μ m v) (hm : 0 < m) (hw : Measurable w)
    (hC : 0 ≤ C) (h : ∀ x, |w x| ≤ C*|v x|) : Trace μ m w := by
  apply (Integrable.const_mul hv (C^(q m))).mono'
    (show Measurable (fun x => |w x|^(q m)) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
      ← mul_rpow hC (abs_nonneg _)]
    exact rpow_le_rpow (abs_nonneg _) (h x) (q_pos hm).le

theorem Trace.subtract (hu : Trace μ m u) (hv : Trace μ m v) (hm : 0 < m)
    (h₁ : Measurable u) (h₂ : Measurable v) : Trace μ m (fun x => u x-v x) := by
  apply ((Integrable.add hu hv).const_mul ((2:ℝ)^(q m))).mono'
    (show Measurable (fun x => |u x-v x|^(q m)) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact (rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (q_pos hm).le).trans
      (PowerTest.sum_power (q_pos hm).le (abs_nonneg _) (abs_nonneg _))

structure Step (μ : Measure X) (κ : Measure (X × X)) (m h : ℝ)
    (u f : X → ℝ) (G : Energy κ) : Prop where
  finite : Integrable u μ
  power : Power κ m u G
  trace : Trace μ m (pressure m ∘ u)
  equation : ∀ w W, Test κ w W → Trace μ m w →
    dual μ u w - dual μ f w = -⟪h • G,W⟫

theorem Step.gap (hu : Step μ κ m h u f G) (hv : Step μ κ m h v g F)
    (hm : 0 < m) (hh : 0 < h) (hf : Integrable f μ) (hg : Integrable g μ) :
    OrderGap.gap μ u v ≤ OrderGap.gap μ f g := by
  have hw := hu.power.sub hv.power
  have hi : Trace μ m (ImplicitFlow.trace m u v) :=
    hu.trace.subtract hv.trace hm hu.power.meas hv.power.meas
  refine gap_test hm hw hu.finite hv.finite ?_
  intro n Z hZ hz
  have hP : Trace μ m (positive n ∘ ImplicitFlow.trace m u v) := by
    apply hi.dominated hm hZ.meas (Nat.cast_nonneg n)
    intro x
    let r := ImplicitFlow.trace m u v x
    rw [Function.comp_apply,abs_of_nonneg (positive_range _ _).1]
    exact (min_le_left _ _).trans (max_le
      (mul_le_mul_of_nonneg_left (le_abs_self r) (Nat.cast_nonneg n)) (by positivity))
  have h₁ := hu.equation _ _ hZ hP
  have h₂ := hv.equation _ _ hZ hP
  rw [real_inner_smul_left] at h₁ h₂
  rw [inner_sub_left] at hz
  linarith only [h₁,h₂,forcing hw hf hg n,mul_nonneg hh.le hz]

#print axioms Step.gap

end NonLocalLib.Application.E6Jump
