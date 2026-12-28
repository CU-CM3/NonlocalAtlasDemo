module

public import NonLocalLib.Application.I6FifthWindow
public import NonLocalLib.Application.I6FifthDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every sine product is dominated by a positive Dirichlet bubble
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

open Real

theorem sin_nat_cap (n : ℕ) (x : ℝ) :
    |sin (n*x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem sin_int_cap (k : ℤ) (x : ℝ) :
    |sin (k*x)| ≤ (k.natAbs:ℝ) * |sin x| := by
  have he := sin_nat_cap k.natAbs x
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at he
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rcases le_total 0 (k:ℝ) with hp|hp
  · rw [abs_of_nonneg hp] at he ⊢
    exact he
  rw [abs_of_nonpos hp,neg_mul,sin_neg,abs_neg] at he
  rwa [abs_of_nonpos hp]

namespace Axes
variable (E : Axes d) (hx : E.region T)
theorem dominates (k : Fin d → ℤ) (x : Plane d) :
    ‖E.atom k x‖ ≤ (∏ i, ((k i).natAbs:ℝ)) * |E.atom (fun _ => 1) x| := by
  rw [Real.norm_eq_abs,atom,atom,Finset.abs_prod,Finset.abs_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [Int.cast_one,one_mul]
  exact sin_int_cap (k i) (E.angle i x)

include hx in
theorem bubble :
    ∃ p : Field d, (∀ x ∈ frontier (body T), p.u x = 0) ∧
      (∀ x ∈ interior (body T), 0 < p.u x) ∧
      ∀ k : Fin d → ℤ, ∃ K ≥ (0:ℝ), ∀ x ∈ body T, ‖E.atom k x‖ ≤ K * |p.u x| := by
  obtain ⟨p,hp,_⟩ := E.diagonal fun _ => 1
  refine ⟨p,?_,?_,?_⟩
  · intro x hx'
    rw [hp]
    exact E.vanishes hx _ hx'
  · intro x hx'
    rw [hp]
    exact E.positive hx hx'
  intro k
  refine ⟨∏ i, ((k i).natAbs:ℝ),Finset.prod_nonneg fun _ _ => by positivity,fun x _ => ?_⟩
  rw [hp]
  exact E.dominates k x

#print axioms bubble

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
