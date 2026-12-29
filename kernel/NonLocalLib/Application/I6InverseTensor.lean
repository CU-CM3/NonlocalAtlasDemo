module
public import NonLocalLib.Application.I6InverseScale
public import NonLocalLib.Application.I6FifthTraceExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · tensor-product basis functions on cubical bottom cells
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

/-- A Q₁ nodal polynomial on a cell with affine coordinates is a product
of d affine factors. Boundary hats may also vanish identically. -/
def TensorHat (f : First d) : Prop :=
  f.u = (fun _ => 0) ∨ ∃ (a : Fin d → ℝ) (v : Fin d → Plane d),
    ∀ x, f.u x = ∏ j, linearEval (a j) (v j) x

theorem tensor_degree (a : Fin d → ℝ) (v : Fin d → Plane d) (x z : Plane d)
    (I : Finset (Fin d)) :
    Degree I.card (fun t => ∏ j ∈ I, linearEval (a j) (v j) (Reference.chord x z t)) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Finset.prod_empty]
    exact Degree.const _ _
  | @insert i I hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,add_comm I.card 1]
    exact ((OnLines.affine (a i) (v i)).degree x z).mul ih

theorem TensorHat.onLines {p : First d} (hp : TensorHat p) :
    OnLines d p.u p.grad := by
  refine ⟨p.cont,p.cgrad,fun x z => ?_,fun x z => ?_⟩
  · rcases hp with he | ⟨a,v,he⟩
    · rw [he]
      exact Degree.const _ _
    simpa only [he,Finset.card_univ,Fintype.card_fin] using
      (tensor_degree a v x z Finset.univ)
  have hv : HasDerivAt (Reference.chord x z) ((-(1/2:ℝ)) • (x-z)) 0 :=
    (((hasDerivAt_id' (0:ℝ)).div_const 2).const_sub 1).smul_const (x-z) |>.const_add z
  have ht := (p.derivative (Reference.chord x z 0)).comp_hasDerivAt 0 hv
  rw [chord_zero,innerSL_apply_apply,real_inner_smul_right,inner_sub_right] at ht
  rw [inner_sub_right,show (⟪p.grad x,z⟫-⟪p.grad x,x⟫)/2 =
    -(1/2:ℝ) * (⟪p.grad x,x⟫ - ⟪p.grad x,z⟫) by ring]
  exact ht

variable {D : Form T B A} (U : Hats D) (W : Shapes T)

theorem tensor_subspace (hw : ∀ i j, TensorHat (W.f i j)) :
    U.trial ≤ polynomialSpace D d := by
  rw [Hats.trial,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  change Piecewise D d (U.hat j)
  intro i
  refine ⟨_,_,(hw i j).onLines,?_⟩
  filter_upwards [U.basis i j,ae_restrict_mem (compact_piece T i).measurableSet] with x hx hm
  have he := hx.trans (W.local_eq i j x hm).symm
  exact ⟨congrArg Prod.fst he,smul_right_injective _ T.positive.ne' (congrArg Prod.snd he)⟩

#print axioms tensor_degree
#print axioms TensorHat.onLines
#print axioms tensor_subspace

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
