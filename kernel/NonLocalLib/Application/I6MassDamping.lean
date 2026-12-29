module
public import NonLocalLib.Application.I6ScalarComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Suppressing the first- and zero-order errors by a common shift
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form

variable {c δ m t ε : ℝ}
variable (D : Form T B A) [CompleteSpace F]

theorem raised_identity {v : F} {y : Lp ℝ 2 (baseVol T)} (hy : B.inc.adjoint y = v)
    (t : ℝ) :
    ‖y + t • B.inc v‖^2 = ‖y‖^2 + 2*t*‖v‖^2 + t^2*‖B.inc v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,← B.inc.adjoint_inner_left,hy,
    real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem damped (ha : 1 ≤ A) (he : Elliptic D) (ht : 0 ≤ t) (hε : 0 < ε)
    {L : ℝ} (hg : L^2*A ≤ ε^2*(2*t)) (hb : A ≤ ε*t)
    {v : F} {q : MatrixSpace T} (hq : (D.pair v,q) ∈ secondGraph T)
    {y : Lp ℝ 2 (baseVol T)} (hy : B.inc.adjoint y = v) :
    let K := ‖y + t • B.inc v‖
    ‖q‖ ≤ Real.sqrt A*K ∧ L*‖D.grad v‖ ≤ ε*K ∧ A*‖B.inc v‖ ≤ ε*K := by
  have hp := zero_lt_one.trans_le ha
  let K := ‖y + t • B.inc v‖
  have hk : 0 ≤ K := norm_nonneg _
  have hv : 0 ≤ 2*t*‖v‖^2 := by positivity
  have hu := mul_nonneg (sq_nonneg t) (sq_nonneg ‖B.inc v‖)
  have h₀ : K^2 = ‖y‖^2 + 2*t*‖v‖^2 + t^2*‖B.inc v‖^2 := raised_identity hy t
  have h₁ : ‖q‖^2 ≤ A*‖y‖^2 := he v q hq y (fun w => by rw [← hy,B.inc.adjoint_inner_left])
  refine ⟨le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hk),
    le_of_sq_le_sq ?_ (mul_nonneg hε.le hk),?_⟩
  · rw [mul_pow,Real.sq_sqrt hp.le]
    exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith only [h₀,hv,hu]) hp.le)
  · rw [mul_pow,mul_pow]
    apply (mul_le_mul_of_nonneg_left (D.gradient_cost ha v) (sq_nonneg L)).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hg (sq_nonneg ‖v‖)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₀,hu,sq_nonneg ‖y‖]) (sq_nonneg ε)
  have hh : t*‖B.inc v‖ ≤ K := by
    apply le_of_sq_le_sq _ hk
    rw [mul_pow]
    linarith only [h₀,hv,sq_nonneg ‖y‖]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hh hε.le))

omit [CompleteSpace F] in
theorem choose_mass (A L : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ m ≥ A, L^2*A ≤ ε^2*(2*(c*m)) ∧ A ≤ ε*(c*m) := by
  let b := L^2*A/(ε^2*2*c)
  let r := A/(ε*c)
  refine ⟨max A (max b r),le_max_left _ _,?_,?_⟩
  · have hb : b ≤ max A (max b r) := (le_max_left _ _).trans (le_max_right _ _)
    exact ((div_le_iff₀ (by positivity : 0 < ε^2*2*c)).mp hb).trans_eq (by ring)
  have hr : r ≤ max A (max b r) := (le_max_right _ _).trans (le_max_right _ _)
  exact ((div_le_iff₀ (by positivity : 0 < ε*c)).mp hr).trans_eq (by ring)

#print axioms raised_identity
#print axioms damped
#print axioms choose_mass

end Form

end NonLocalLib.Application.I6.Graded.Fifth
