module

public import NonLocalLib.Application.I6FifthLiftLip
public import NonLocalLib.Application.I6FifthLocalGradient
public import NonLocalLib.Application.I6FifthZeroExt
public import NonLocalLib.Application.I6FifthHats
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conforming Sobolev hats from locally matched cell shapes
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

open scoped Classical
namespace Shapes
variable (P : Shapes T) {τ : Measure (Plane d)} [IsFiniteMeasure τ] {L : ℝ}
    (S : Strips T τ L)

include S in
theorem local_model (j : σ) :
    ∃ w : HOne T, S.trace w = 0 ∧ values T w = readField T (P.lipschitz j).continuous ∧
      ∀ i, ∀ᵐ x ∂volume.restrict (piece T i), gradients T w x = (P.f i j).grad x := by
  obtain ⟨w,hw,ht⟩ := S.lift_lipschitz (P.lipschitz j)
  refine ⟨w,?_,hw,fun i => ?_⟩
  · rw [ht]
    apply Lp.ext
    filter_upwards [S.boundary,S.read_eq (P.lipschitz j).continuous,Lp.coeFn_zero ℝ 2 τ]
      with x hx he hz
    rw [he,hz,P.vanish j hx.2]
    rfl
  obtain ⟨z,hz,hz',_⟩ := S.lift_first (P.f i j)
  have he : ∀ᵐ x ∂baseVol T, x ∈ interior (piece T i) → values T w x = values T z x := by
    rw [hw,hz]
    filter_upwards [read_ae T (P.lipschitz j).continuous,read_ae T (P.f i j).cont] with x hx hy
    intro hi
    rw [hx,hy,P.piece_eq i j (interior_subset hi)]
  have hh := local_grad w z isOpen_interior (interior_mono (piece_sub T i)) he
  rw [hz'] at hh
  filter_upwards [on_piece hh i,on_piece (read_ae T (P.f i j).cgrad) i,
    ae_restrict_of_ae (ae_inner T),ae_restrict_mem (compact_piece T i).measurableSet] with x ha hb hc hd
  exact (ha (hc i hd)).trans hb

variable [CompleteSpace F] (D : Form T B A)

include P S D in
theorem realize (ha : 1 ≤ A) (j : σ) : ∃ v : F, ∀ i, ∀ᵐ x ∂volume.restrict (piece T i),
    (B.inc v x,h • D.grad v x) =
      if j ∈ (T.S i).nodes ∧ ¬ T.boundary j then (T.S i).phi j x else 0 := by
  obtain ⟨w,ht,hw,hg⟩ := P.local_model S j
  obtain ⟨v,hv,_⟩ := S.ordinary.kernel D S.family ha w ht
  have hb : B.inc v = readField T (P.lipschitz j).continuous :=
    (S.ordinary.image D v).symm.trans ((congrArg (values T) hv).trans hw)
  have hd : D.grad v = gradients T w :=
    (S.ordinary.grad_form D v).symm.trans (congrArg (gradients T) hv)
  refine ⟨v,fun i => ?_⟩
  rw [hb,hd]
  filter_upwards [on_piece (read_ae T (P.lipschitz j).continuous) i,hg i,
    ae_restrict_mem (compact_piece T i).measurableSet] with x hx hy hz
  rw [hx,hy,P.piece_eq i j hz,P.local_eq _ _ _ hz]

/-- No global H¹ shape functions are assumed. They are constructed
using the common cell values, element gradients and zero boundary data. -/
def hats (ha : 1 ≤ A) : Hats D where
  hat j := (P.realize S D ha j).choose
  basis i j := (P.realize S D ha j).choose_spec i

#print axioms hats

end Shapes

end NonLocalLib.Application.I6.Graded.Fifth
