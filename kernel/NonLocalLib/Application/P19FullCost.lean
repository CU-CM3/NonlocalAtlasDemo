module
public import NonLocalLib.Application.P19MixedCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform projected charge bound in both vector slots
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}


theorem BD.both_charges (h : BD U w) (e : Body d) :
    ∀ᵐ y : Screen e ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧
      ∀ p q, mixedCost U w e p q y s (K * ‖p‖ * ‖q‖) := by
  let A := EuclideanSpace.basisFun (Fin d) ℝ
  filter_upwards [ae_all_iff.mpr fun i => h.row_charges e (A i)] with y hy
  choose K hk s hs hcost using hy
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < s i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (gt_mem_nhds (hs i))
  obtain ⟨r,hr,ht⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    hsmall).exists
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hk i,r,hr,?_⟩
  intro p q t ht0 htr φ hp hb M hm hφ
  let L := linearCost h.1 hp p
  have he (z) : L z = component U w p z φ := by
    change component U w z p φ = _
    unfold component
    ring
  rw [← he]
  conv_lhs => rw [← A.sum_repr q,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul,abs_mul,he]
  have hv : |A.repr q i| ≤ ‖q‖ := by
    rw [A.repr_apply_apply]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [A.norm_eq_one]; ring)
  have hw := hcost i p t ht0 (htr.trans (ht i).le) φ hp hb M hm hφ
  exact (mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)

#print axioms BD.both_charges

end NonLocalLib.Application.P19.BoundedDeformation
