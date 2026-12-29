module
public import NonLocalLib.Application.P19AllCharges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Projecting arbitrary components of the strain onto a common screen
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

def mixedCost (U : Set (Body d)) (w : Body d → Body d) (e p q : Body d)
    (y : Screen e) (s K : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ s → ∀ φ : Body d → ℝ, TestOn U φ →
    (∀ x, φ x ≠ 0 → screenMap e x ∈ closedBall y t) → ∀ M, 0 ≤ M → (∀ x, |φ x| ≤ M) →
    |component U w p q φ| ≤ K * t^Module.finrank ℝ (Screen e) * M

theorem BD.projected (h : BD U w) (e p q : Body d) :
    ∀ᵐ y : Screen e ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧ mixedCost U w e p q y s K := by
  obtain ⟨_,m,_,hact⟩ := h.acts p q
  have := m.pos_finite
  have := m.neg_finite
  filter_upwards [projected_charge m.pos e,projected_charge m.neg e] with y hp hn
  obtain ⟨K,hk,s,hs,hp⟩ := hp
  obtain ⟨L,hl,t,ht,hn⟩ := hn
  refine ⟨K+L,by positivity,min s t,lt_min hs ht,fun r hr hr' φ hd hb M hM hφ => ?_⟩
  rw [hact φ hd,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (hp _ hr (le_min_iff.mp hr').1 _ hd.diff.continuous hd.compact hb M hM hφ)
    (hn _ hr (le_min_iff.mp hr').2 _ hd.diff.continuous hd.compact hb M hM hφ))

theorem BD.row_charges (h : BD U w) (e q : Body d) :
    ∀ᵐ y : Screen e ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧
      ∀ p, mixedCost U w e p q y s (K * ‖p‖) := by
  let A := EuclideanSpace.basisFun (Fin d) ℝ
  filter_upwards [ae_all_iff.mpr fun i => h.projected e (A i) q] with y hy
  choose K hk s hs hcost using hy
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < s i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (gt_mem_nhds (hs i))
  obtain ⟨r,hr,ht⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    hsmall).exists
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hk i,r,hr,?_⟩
  intro p t ht0 htr φ hp hb M hm hφ
  let L := linearCost h.1 hp q
  change |L p| ≤ _
  conv_lhs => rw [← A.sum_repr p,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul,abs_mul]
  have hv : |A.repr p i| ≤ ‖p‖ := by
    rw [A.repr_apply_apply]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [A.norm_eq_one]; ring)
  have hw : |L (A i)| ≤ K i * t^Module.finrank ℝ (Screen e) * M :=
    hcost i t ht0 (htr.trans (ht i).le) φ hp hb M hm hφ
  exact (mul_le_mul hv hw (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)

#print axioms BD.projected
#print axioms BD.row_charges

end NonLocalLib.Application.P19.BoundedDeformation
