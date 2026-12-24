module

public import NonLocalLib.Kernel.DualProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the minimizer of a discrete total-variation functional

The trial image space is Hilbert. The gradients are measured by a sum of
fiber norms. The norm bound on the divergence controls the fixed-point
iteration, and a support equality gives an explicit primal gap.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DualProduct
open Set Filter Topology DualBall
open scoped RealInnerProductSpace

variable {I E F : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : Fields I E →L[ℝ] F) (G : F →L[ℝ] Fields I E) (f : F)
    {a τ : ℝ} {p : Fields I E}

def tv (v : F) := ∑ i, ‖G v i‖

def rof (a : ℝ) (v : F) := tv G v + a * ‖v - f‖^2

def recover (a : ℝ) (p : Fields I E) := f - (2 * a)⁻¹ • D p

variable (adj : ∀ q y, ⟪D q, y⟫ = -⟪q, G y⟫)

include adj in
theorem support (hp : p ∈ feasible I E) (v : F) : ⟪D p, v⟫ ≤ tv G v := by
  rw [adj, tv, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← inner_neg_left]
  apply (inner_le _ _).trans
  rw [norm_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp i)

omit [Fintype I] in
theorem scaled (ha : 0 < a) (p : Fields I E) :
    G (recover D f a p) = -((2 * a)⁻¹) • direction D G ((2 * a) • f) p := by
  rw [recover, direction, map_sub, map_smul, map_sub, map_smul, neg_smul, smul_sub,
    inv_smul_smul₀ (by positivity : 2*a ≠ 0), neg_sub]

include adj in
theorem equality (ha : 0 < a) (ht : 0 < τ)
    (h : update D G ((2 * a) • f) τ p = p) :
    ⟪D p, recover D f a p⟫ = tv G (recover D f a p) := by
  rw [adj, tv, scaled D G f ha, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let g := direction D G ((2 * a) • f) p i
  have eq : step τ (p i) g = p i := congrArg (fun y : Fields I E => y i) h
  change -⟪p i, -((2*a)⁻¹) • g⟫ = ‖-((2*a)⁻¹) • g‖
  rw [real_inner_smul_right, contact ht eq, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity), neg_mul, neg_neg]

include adj in
theorem primal (ha : 0 < a) (ht : 0 < τ) (hp : p ∈ feasible I E)
    (h : update D G ((2 * a) • f) τ p = p) (v : F) :
    rof G f a (recover D f a p) + a * ‖v - recover D f a p‖^2 ≤ rof G f a v := by
  let u := recover D f a p
  have eq : ⟪D p, u⟫ = tv G u := equality D G f adj ha ht h
  have he : -(2*a) • (u - f) = D p := by
    rw [show u = f - (2*a)⁻¹ • D p from rfl, sub_right_comm, sub_self, zero_sub,
      neg_smul, smul_neg, neg_neg, smul_inv_smul₀ (by positivity : 2*a ≠ 0)]
  have hc : ⟪D p,v⟫ - ⟪D p,u⟫ = -(2*a) * ⟪v - u, u - f⟫ := by
    rw [← inner_sub_right, ← he, real_inner_smul_left, real_inner_comm (v - u)]
  have hsplit : ‖v - f‖^2 = ‖v - u‖^2 + 2*⟪v - u, u - f⟫ + ‖u - f‖^2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  change tv G u + a * ‖u - f‖^2 + a * ‖v - u‖^2 ≤ tv G v + a * ‖v - f‖^2
  rw [hsplit]
  linarith only [support D G adj hp v, hc, eq]

include adj in
theorem minimize [FiniteDimensional ℝ E] (ha : 0 < a) (ht : 0 < τ)
    (hs : τ * ‖D‖ ^ 2 ≤ 1)
    (p : ℕ → Fields I E) (init : p 0 = 0)
    (iter : ∀ n, p (n+1) = update D G ((2 * a) • f) τ (p n)) :
    ∃ u, Tendsto (fun n => recover D f a (p n)) atTop (𝓝 u) ∧
      ∀ v, rof G f a u + a * ‖v - u‖^2 ≤ rof G f a v := by
  obtain ⟨q,hq,hf,lim⟩ := convergence D G ((2 * a) • f) τ adj ht hs p init iter
  refine ⟨recover D f a q, ?_, primal D G f adj ha ht hq hf⟩
  exact tendsto_const_nhds.sub (lim.const_smul ((2*a)⁻¹))

end NonLocalLib.Kernel.DualProduct
