module
public import NonLocalLib.Application.I6MixedGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Uniqueness of the Hessian from its distributional action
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

theorem row_weak {u : PairSpace T} {q : MatrixSpace T} (hq : (u,q) ∈ secondGraph T)
    (f : Field d) (hf : tsupport f.u ⊆ interior (body T)) (a b : Plane d) :
    ⟪rowEntry T a b q,readField T f.cont⟫ =
      -⟪slopeEntry T b u.2,readField T (slope_cont f a)⟫ := by
  have hc : IsClosed {z : PairSpace T × MatrixSpace T |
      ⟪rowEntry T a b z.2,readField T f.cont⟫ =
        -⟪slopeEntry T b z.1.2,readField T (slope_cont f a)⟫} :=
    isClosed_eq (((rowEntry T a b).continuous.comp continuous_snd).inner continuous_const)
      ((((slopeEntry T b).continuous.comp continuous_fst.snd).inner continuous_const).neg)
  change (u,q) ∈ closure (Set.range (jet T)) at hq
  refine closure_minimal ?_ hc hq
  rintro _ ⟨v,rfl⟩
  change ⟪rowEntry T a b (readField T v.smooth),readField T f.cont⟫ =
    -⟪slopeEntry T b (readField T v.cgrad),readField T (slope_cont f a)⟫
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((mixed_parts f v hf a b).trans ?_)
  · apply integral_congr_ae
    filter_upwards [read_ae T f.cont,read_ae T v.smooth,row_ae T a b (readField T v.smooth)]
      with x h₁ h₂ h₃
    rw [Real.inner_apply,h₁,h₃,h₂,mul_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [read_ae T (slope_cont f a),read_ae T v.cgrad,
    slope_ae T b (readField T v.cgrad)] with x h₁ h₂ h₃
  rw [Real.inner_apply,h₁,h₃,h₂,real_inner_comm (v.grad x) b,mul_comm]
  rfl

theorem no_hessian {q : MatrixSpace T} (hq : (0,q) ∈ secondGraph T) : q = 0 := by
  have h₀ (a b : Plane d) : rowEntry T a b q = 0 := by
    apply test_zero
    intro f hf
    rw [row_weak hq f hf]
    simp
  have h₁ (i j : Fin d) : ∀ᵐ x ∂baseVol T, ⟪frame d j,q x (frame d i)⟫ = 0 := by
    have ht := row_ae T (frame d i) (frame d j) q
    rw [h₀] at ht
    filter_upwards [ht,Lp.coeFn_zero ℝ 2 (baseVol T)] with x hx hz
    exact hx.symm.trans hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h₁ i),
    Lp.coeFn_zero (Plane d →L[ℝ] Plane d) 2 (baseVol T)] with x hx hz
  rw [hz,Pi.zero_apply]
  apply ContinuousLinearMap.coe_injective
  apply (frame d).toBasis.ext
  intro i
  change q x (frame d i) = 0
  apply (frame d).repr.injective
  ext j
  rw [OrthonormalBasis.repr_apply_apply,hx,map_zero]
  rfl

theorem unique_hessian {u : PairSpace T} {p q : MatrixSpace T}
    (hp : (u,p) ∈ secondGraph T) (hq : (u,q) ∈ secondGraph T) : p = q := by
  have hz : (u-u,p-q) ∈ secondGraph T := (secondGraph T).sub_mem hp hq
  rw [sub_self] at hz
  exact sub_eq_zero.mp (no_hessian hz)

#print axioms row_weak
#print axioms no_hessian
#print axioms unique_hessian

end NonLocalLib.Application.I6.Graded.Fifth
