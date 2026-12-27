module

public import NonLocalLib.Application.N16JacobiDifferentiate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dimension-dependent recurrence for the even moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem coordinate_sum (B : OrthonormalBasis (Fin n) ℝ E) (hu : ‖u‖ = 1) :
    ∑ l, ⟪u,B l⟫^2 = 1 := by
  rw [← one_pow 2,← hu,← real_inner_self_eq_norm_sq,← B.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq,real_inner_comm (B l) u]

omit [Nontrivial E] in
theorem mixed_trace (B : OrthonormalBasis (Fin n) ℝ E) (i : ℕ) (u : E) :
    ∑ l, mixed (2*i) 2 u (B l) = moment i u := by
  unfold mixed moment
  rw [← integral_finsetSum _ (by intros;apply sphere_int;fun_prop)]
  apply integral_congr_ae
  filter_upwards with w
  rw [← Finset.mul_sum]
  have h := coordinate_sum B (mem_sphere_zero_iff_norm.mp w.property)
  have he : ∑ l, ⟪B l,w.val⟫^2 = 1 := by
    conv_rhs => rw [← h]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]
  rw [he,mul_one]

theorem moment_recur (i : ℕ) (hu : ‖u‖ = 1) :
    (2*(i:ℝ)+1) * moment i u = ((finrank ℝ E:ℝ)+2*i) * moment (i+1) u := by
  let B := stdOrthonormalBasis ℝ E
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun l _ => second_mixed i hu (B l))
  rw [← Finset.mul_sum,mixed_trace,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,coordinate_sum B hu] at he
  simp only [B.norm_eq_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  linarith only [he]

end NonLocalLib.Application.N16.Jacobi
