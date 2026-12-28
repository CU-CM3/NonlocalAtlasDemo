module

public import NonLocalLib.Application.I6FifthGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laplacian identity through horizontal Sobolev completion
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

abbrev frame (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

def lap (v : Field d) (x : Plane d) := ∑ i, curvature v (frame d i) x

theorem lap_cont (v : Field d) : Continuous (lap v) :=
  continuous_finsetSum _ (fun i _ => curvature_cont v (frame d i))

theorem frame_inner (u v : Field d) (x : Plane d) :
    ⟪u.grad x,v.grad x⟫ = ∑ i, slope u (frame d i) x * slope v (frame d i) x := by
  have he := congrArg (innerSL ℝ (u.grad x)) ((frame d).sum_repr (v.grad x))
  simp only [map_sum,map_smul,innerSL_apply_apply,OrthonormalBasis.repr_apply_apply,
    smul_eq_mul] at he
  apply he.symm.trans
  exact Finset.sum_congr rfl fun i _ => by rw [slope,slope,real_inner_comm (v.grad x),mul_comm]

theorem inner_read {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : Board d h C N ι σ) {f g : Plane d → G} (hf : Continuous f) (hg : Continuous g) :
    ⟪readField T hf,readField T hg⟫ = ∫ x in body T, ⟪f x,g x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read_ae T hf,read_ae T hg] with x hx hy
  rw [hx,hy]

theorem compact_green (u v : Field d) (ht : tsupport u.u ⊆ interior (body T)) :
    ⟪readField T u.cgrad,readField T v.cgrad⟫ =
      -⟪readField T u.cont,readField T (lap_cont v)⟫ := by
  rw [inner_read,inner_read]
  have he (x : Plane d) : ⟪u.u x,lap v x⟫ = ∑ i, u.u x * curvature v (frame d i) x := by
    rw [Real.inner_apply,lap,Finset.mul_sum]
  simp_rw [frame_inner,he]
  rw [integral_finsetSum,integral_finsetSum,← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    rw [dir_green u v ht (frame d i),neg_neg]
  · exact fun i _ => (u.cont.mul (curvature_cont v (frame d i))).continuousOn.integrableOn_compact
      (compact_body T)
  · exact fun i _ => ((slope_cont u (frame d i)).mul
      (slope_cont v (frame d i))).continuousOn.integrableOn_compact (compact_body T)

theorem Form.green (D : Form T B A) (u : F) (v : Field d) :
    ⟪D.grad u,readField T v.cgrad⟫ = -⟪B.inc u,readField T (lap_cont v)⟫ := by
  have hz : D.pair u ∈ zeroSpace T := by rw [← D.domain]; exact ⟨u,rfl⟩
  have hc : IsClosed {z : PairSpace T |
      ⟪z.2,readField T v.cgrad⟫ = -⟪z.1,readField T (lap_cont v)⟫} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const).neg
  refine closure_minimal ?_ hc hz
  rintro _ ⟨f,hf,rfl⟩
  exact compact_green f v hf

#print axioms Form.green

end NonLocalLib.Application.I6.Graded.Fifth
