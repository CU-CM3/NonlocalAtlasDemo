module

public import NonLocalLib.Application.I6FifthShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-order spectral regularity by summing the dyadic shell estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base H F} {x : H} {t K : ℝ}

theorem finite_spectral (ha : Approximable B x K) (ht : 0 < t) (n : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, B.e i ≤ 4^n) :
    (∑ i ∈ S, (B.e i)^t * ⟪B.basis i,x⟫^2) ≤
      ‖x‖^2 + 4 * (4:ℝ)^t * K * ∑ j ∈ Finset.range n, (ratio t)^j := by
  induction n generalizing S with
  | zero =>
    have h₀ := (B.at_zero x).2 S
    simp only [Real.rpow_zero,one_mul] at h₀
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    apply le_trans _ h₀
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.rpow_le_one (B.e_pos i).le (by simpa using hs i hi) ht.le)
  | succ n ih =>
    let p := fun i => B.e i ≤ 4^n
    have h₁ := ih (S.filter p) fun _ hi => (Finset.mem_filter.mp hi).2
    have h₂ := shell_bound ha ht n (S.filter (fun i => ¬p i)) (by
      intro i hi
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
      exact ⟨(not_le.mp hn).le,hs i hi⟩)
    rw [← Finset.sum_filter_add_sum_filter_not S p,Finset.sum_range_succ]
    exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem spectral_bound (ha : Approximable B x K) (hn : 0 ≤ K)
    (ht : t ∈ Ioo (0:ℝ) (1/2)) (S : Finset ℕ) :
    (∑ i ∈ S, (B.e i)^t * ⟪B.basis i,x⟫^2) ≤
      ‖x‖^2 + 4 * (4:ℝ)^t * K * (1-ratio t)⁻¹ := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (∑ i ∈ S, B.e i) (by norm_num : (1:ℝ)<4)
  have hs (i) (hi : i ∈ S) : B.e i ≤ 4^n :=
    (Finset.single_le_sum (f := B.e) (fun i _ => (B.e_pos i).le) hi).trans h.le
  obtain ⟨hr,hq⟩ := ratio_good ht.2
  apply (finite_spectral ha ht.1 n S hs).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (hasSum_geometric_of_lt_one hr hq).summable.sum_le_tsum _ (fun i _ => pow_nonneg hr i)
    |>.trans_eq (hasSum_geometric_of_lt_one hr hq).tsum_eq

#print axioms spectral_bound

end NonLocalLib.Application.I6.Graded.Fifth
