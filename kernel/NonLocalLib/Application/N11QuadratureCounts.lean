module

public import NonLocalLib.Application.N11ElementSum
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Assembly with the actual counts of cells and edges

arXiv:1708.03912v1, Appendix B, proof of Theorem 10, from the local
errors to the two sums preceding the mesh-size count. The triangle and
edge orders may vary, as long as the local maxima bound the entries.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Elements

open Finset Real

variable {ι τ ε : Type*}

theorem aggregate [Fintype τ] (w U V : τ → ℝ) {B : ℝ}
    (hu : ∀ i, 0 ≤ U i) (hv : ∀ i, 0 ≤ V i) (hb : 0 ≤ B)
    (h : ∀ i, |w i| ≤ B * (√(U i) * √(V i))) :
    |∑ i, w i| ≤ B * (√(∑ i, U i) * √(∑ i, V i)) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hb
  simpa only [sq_sqrt (hu _),sq_sqrt (hv _)] using
    sum_mul_le_sqrt_mul_sqrt univ (fun i => √(U i)) (fun i => √(V i))

theorem double_mass [Fintype τ] (U : τ → ℝ) :
    (∑ p : τ × τ, (U p.1 + U p.2)) = (2 * Fintype.card τ : ℝ) * ∑ i, U i := by
  simp only [Fintype.sum_prod_type,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  ring

theorem trace_mass (ε : Type*) [Fintype τ] [Fintype ε] (U : τ → ℝ) :
    (∑ p : τ × ε, U p.1) = (Fintype.card ε : ℝ) * ∑ i, U i := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum]

theorem factor {a : ℝ} (ha : 0 ≤ a) (x y b : ℝ) :
    b * (√(a*x) * √(a*y)) = b * a * (√x * √y) := by
  rw [sqrt_mul ha,sqrt_mul ha,mul_mul_mul_comm,mul_self_sqrt ha,mul_assoc b]

variable [DecidableEq ι] [Fintype τ] [Fintype ε]

def normP1 (s : τ → Finset ι) (A : τ → ℝ) (u : ι → ℝ) :=
  √(∑ k, mass (A k) (s k) u)

-- claim: N11-t10@1
/-- Appendix B assembly step for planar affine nodal elements.
The two local bounds use entry maxima divided by the smaller of the
two cell areas, or by the cell area for an edge. The estimate keeps
the actual number of boundary edges. The local quadrature estimates,
change of variables to physical triangles, and control of trace
cardinality in terms of the degrees of freedom remain separate. -/
theorem assembled (s : τ → Finset ι) (A : τ → ℝ)
    (W : τ → τ → ι → ι → ℝ) (F : τ → ε → ι → ι → ℝ)
    (u v : ι → ℝ) {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (ha : ∀ k, 0 ≤ A k) (hs : ∀ k, (s k).card ≤ 3)
    (hw : ∀ k l, ∀ i ∈ s k ∪ s l, ∀ j ∈ s k ∪ s l,
       |W k l i j| ≤ B * min (A k) (A l))
    (hf : ∀ k e, ∀ i ∈ s k, ∀ j ∈ s k, |F k e i j| ≤ D * A k) :
    |(∑ k, ∑ l, block (s k ∪ s l) (W k l) u v) +
      ∑ k, ∑ e, block (s k) (F k e) u v| ≤
        (144 * Fintype.card τ * B + 36 * Fintype.card ε * D) *
          (normP1 s A u * normP1 s A v) := by
  let U := fun k => mass (A k) (s k) u
  let V := fun k => mass (A k) (s k) v
  have hu (k) : 0 ≤ U k := mass_pos (ha k) _ _
  have hv (k) : 0 ≤ V k := mass_pos (ha k) _ _
  have six (k l) : ((s k ∪ s l).card:ℝ) ≤ 6 := by
    have hh : (s k ∪ s l).card ≤ 6 :=
      (card_union_le _ _).trans (Nat.add_le_add (hs k) (hs l))
    exact_mod_cast hh
  have three (k) : ((s k).card:ℝ) ≤ 3 := by exact_mod_cast hs k
  have t := aggregate (fun p : τ × τ => block (s p.1 ∪ s p.2) (W p.1 p.2) u v)
    (fun p => U p.1 + U p.2) (fun p => V p.1 + V p.2)
    (fun _ => add_nonneg (hu _) (hu _)) (fun _ => add_nonneg (hv _) (hv _))
    (by positivity : 0 ≤ 12 * 6 * B) (fun p =>
      block_bound _ _ _ _ (le_min (ha p.1) (ha p.2)) hb
        (six p.1 p.2)
        (hw p.1 p.2) (mass_pair (ha _) (ha _) _ _ u) (mass_pair (ha _) (ha _) _ _ v))
  have e := aggregate (fun p : τ × ε => block (s p.1) (F p.1 p.2) u v)
    (fun p => U p.1) (fun p => V p.1) (fun _ => hu _) (fun _ => hv _)
    (by positivity : 0 ≤ 12 * 3 * D) (fun p =>
      block_bound _ _ _ _ (ha p.1) hd (three p.1) (hf p.1 p.2)
        (mass_control (ha _) _ u) (mass_control (ha _) _ v))
  rw [double_mass U,double_mass V,factor (by positivity),Fintype.sum_prod_type] at t
  rw [trace_mass ε U,trace_mass ε V,factor (by positivity),Fintype.sum_prod_type] at e
  refine (abs_add_le _ _).trans ((add_le_add t e).trans_eq ?_)
  unfold normP1 U V
  ring

#print axioms aggregate
#print axioms assembled

end NonLocalLib.Application.N11.Elements
