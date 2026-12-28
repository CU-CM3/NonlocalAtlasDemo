module

public import NonLocalLib.Application.H7FifthInversion
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Returning the complex convolution to the real Galerkin equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {smooth : Bool}
open NonLocalLib.Application.H9Generating (conv)
open scoped RealInnerProductSpace
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {W : ℕ → Y} {B : Y →ₗ[ℝ] Y}

theorem coeff_initial (ht : 0 < τ) (α : ℝ) :
    ((τ^α:ℝ):ℂ) * rowCoeff α τ 0 = (b α 0:ℂ) := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht α).ne'
  rw [rowCoeff,cellCoeff,Complex.ofReal_div,mul_div_cancel₀ _ hn]

theorem coeff_next (ht : 0 < τ) (α : ℝ) (j : ℕ) :
    ((τ^α:ℝ):ℂ) * rowCoeff α τ (j+1) = -((b α j - b α (j+1):ℝ):ℂ) := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht α).ne'
  rw [rowCoeff,cellCoeff,cellCoeff,Complex.ofReal_div,Complex.ofReal_div,mul_sub,
    mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn,Complex.ofReal_sub,neg_sub]

theorem conv_lift (ht : 0 < τ) (α : ℝ) (L : Y →ₗ[ℝ] E) (hW : W 0 = 0) (k : ℕ) :
    ((τ^α:ℝ):ℂ) • conv (rowCoeff α τ) (fun j => L (W j)) (k+1) =
      L (b α 0 • W (k+1) - history α W (k+1)) := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => rowCoeff α τ i • L (W j))]
  rw [Finset.sum_range_succ',smul_add,smul_smul,coeff_initial ht,Nat.sub_zero,Complex.coe_smul (b α 0),
    Finset.smul_sum,history,hW,smul_zero,zero_add,map_sub,map_smul,map_sum]
  have hk (j : ℕ) : k+1-j-1 = k+1-(j+1) := by omega
  simp only [smul_smul,coeff_next ht,neg_smul,Finset.sum_neg_distrib]
  simp only [hk,Complex.coe_smul,map_smul]
  abel

theorem decrement (h : Rows (b α 0) α τ n B W) (k : ℕ) (hk : k < n) :
    b α 0 • (W 0-W (k+1)) - history α (fun j => W 0-W j) (k+1) =
      τ^α • B (W (k+1)) := by
  have he : history α (fun j => W 0-W j) (k+1) = b α 0 • W 0 - history α W (k+1) := by
    rw [← history_constant α (W 0) (k+1),history,history,history]
    simp only [smul_sub,Finset.sum_sub_distrib]
    abel
  rw [he,smul_sub,← h k hk]
  abel

theorem conv_rows (ht : 0 < τ) (L : Y →ₗ[ℝ] E)
    (h : Rows (b α 0) α τ n B W) (k : ℕ) (hk : k < n) :
    conv (rowCoeff α τ) (fun j => L (W 0-W j)) (k+1) = L (B (W (k+1))) := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht α).ne'
  apply (smul_right_injective E hn)
  dsimp only
  rw [conv_lift (W := fun j => W 0-W j) ht α L (sub_self _),decrement h k hk,
    Complex.coe_smul,map_smul]

theorem to_difference (ht : 0 < τ) (L : Y →ₗ[ℝ] E)
    (inv : ∀ w, U (L (B w)) = L w) (h : Rows (b α 0) α τ n B W) :
    DifferenceRows α τ n U (L (W 0)) (fun j => L (W 0-W j)) := by
  intro j hj
  rcases j with _|k
  · simp [switched,conv]
  have he : conv (rowCoeff α τ) (fun j => U (L (W 0-W j))) (k+1) =
      U (conv (rowCoeff α τ) (fun j => L (W 0-W j)) (k+1)) := by
    simp only [conv,map_sum,map_smul]
  dsimp only
  rw [he,conv_rows ht L h k hj,inv,map_sub,sub_add_cancel,switched,
    ite_eq_right (Nat.succ_ne_zero _),one_smul]

#print axioms to_difference

end NonLocalLib.Application.H7.Fifth
