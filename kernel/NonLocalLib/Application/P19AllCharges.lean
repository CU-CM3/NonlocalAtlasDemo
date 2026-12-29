module
public import NonLocalLib.Application.P19ProjectedCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · One common horizontal density bound for all directions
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

def linearCost (hi : IntegrableOn w U) (hp : TestOn U φ) (e : Body d) :
    Body d →ₗ[ℝ] ℝ where
  toFun p := component U w p e φ
  map_add' a b := component_add hi hp a b e
  map_smul' p q := by
    have ha := smul_work (U:=U) (w:=w) φ q e p 1
    have hb := smul_work (U:=U) (w:=w) φ e q 1 p
    rw [one_smul,mul_one] at ha
    rw [one_smul,one_mul] at hb
    change component U w (p • q) e φ = p * component U w q e φ
    unfold component
    rw [ha,hb]
    ring

theorem BD.all_charges (h : BD U w) (e : Body d) :
    ∀ᵐ y : Screen e ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧
      ∀ p, uniformCost U w e p y s (K * ‖p‖) := by
  let A := EuclideanSpace.basisFun (Fin d) ℝ
  filter_upwards [ae_all_iff.mpr fun i => h.screened e (A i)] with y hy
  choose K hk s hs hcost using hy
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < s i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (gt_mem_nhds (hs i))
  obtain ⟨r,hr,ht⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    hsmall).exists
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hk i,r,hr,?_⟩
  intro p t ht0 htr φ hp hb M hm hφ
  let L := linearCost h.1 hp e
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

#print axioms BD.all_charges

end NonLocalLib.Application.P19.BoundedDeformation
