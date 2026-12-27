module

public import NonLocalLib.Application.C7InteriorCutoff
public import NonLocalLib.Application.C7InteriorPoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Multiplication and its first translation commutator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}

variable {η : E → ℝ} {A : ℝ}


theorem Cut.mem (h : Cut η A) (f : Fields E V) :
    MemLp (fun x => η x • f x) 2 volume := by
  refine (Lp.memLp f).of_le_mul (c := A)
    (h.cont.stronglyMeasurable.smul (Lp.stronglyMeasurable f)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.bound x) (norm_nonneg _)

def Cut.mul (h : Cut η A) (f : Fields E V) := (h.mem f).toLp _

theorem Cut.mul_ae (h : Cut η A) (f : Fields E V) :
    ∀ᵐ x : E, h.mul f x = η x • f x := (h.mem f).coeFn_toLp

theorem Cut.mul_norm (h : Cut η A) (f : Fields E V) : ‖h.mul f‖ ≤ A * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.mul_ae f] with x hx
  rw [hx,norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.bound x) (norm_nonneg _)

theorem Cut.mul_supported (h : Cut η A) (hs : tsupport η ⊆ Ω) (u : Fields E E) :
    Supported Ω (h.mul u) := by
  filter_upwards [h.mul_ae u] with x hx
  intro ho
  rw [hx, image_eq_zero_of_notMem_tsupport (mt (@hs x) ho),zero_smul]

theorem Cut.mul_ax (h : Cut η A) (z : E) (u : Fields E E) :
    ax z (h.mul u) = h.mul (ax z u) := by
  apply Lp.ext
  filter_upwards [ax_ae z (h.mul u),h.mul_ae u,h.mul_ae (ax z u),ax_ae z u] with x ha hb hc hd
  rw [ha,hb,hc,hd,real_inner_smul_right,smul_eq_mul]

theorem Cut.mul_symmetric (h : Cut η A) (f g : Fields E V) :
    ⟪h.mul f,g⟫ = ⟪f,h.mul g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.mul_ae f,h.mul_ae g] with x hf hg
  rw [hf,hg,real_inner_smul_left,real_inner_smul_right]

def Cut.offset (h : Cut η A) (z : E) (f : Fields E V) :=
  tr z (h.mul (tr (-z) f)) - h.mul f

theorem Cut.offset_ae (h : Cut η A) (z : E) (f : Fields E V) :
    ∀ᵐ x : E, h.offset z f x = (η (x+z)-η x) • f x := by
  filter_upwards [Lp.coeFn_sub (tr z (h.mul (tr (-z) f))) (h.mul f),
    tr_ae z (h.mul (tr (-z) f)),h.mul_ae f,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (h.mul_ae (tr (-z) f)),
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (tr_ae (-z) f)]
      with x h₁ h₂ h₃ h₄ h₅
  rw [offset,h₁,Pi.sub_apply,h₂,h₃,h₄,h₅,add_assoc,add_neg_cancel,add_zero,sub_smul]

theorem Cut.offset_bound (h : Cut η A) (z : E) (f : Fields E V) :
    ‖h.offset z f‖ ≤ A * scale z * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.offset_ae z f] with x hx
  rw [hx,norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.first _ _) (norm_nonneg _)

theorem Cut.product (h : Cut η A) (z : E) (f : Fields E V) :
    diff z (h.mul f) = h.mul (diff z f) + h.offset z (tr z f) := by
  apply Lp.ext
  filter_upwards [diff_ae z (h.mul f),h.mul_ae f,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (h.mul_ae f),
    Lp.coeFn_add (h.mul (diff z f)) (h.offset z (tr z f)),h.mul_ae (diff z f),
    h.offset_ae z (tr z f),diff_ae z f,tr_ae z f] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁,h₂,h₃,h₄,Pi.add_apply,h₅,h₆,h₇,h₈,sub_smul,smul_sub]
  abel

theorem Cut.product_bound (h : Cut η A) (z : E) (f : Fields E V) :
    ‖diff z (h.mul f)‖ ≤ A * ‖diff z f‖ + A * scale z * ‖f‖ := by
  rw [h.product]
  refine (norm_add_le _ _).trans (add_le_add (h.mul_norm _) ?_)
  exact (h.offset_bound _ _).trans_eq (by rw [LinearIsometry.norm_map])

end NonLocalLib.Application.C7.Interior
