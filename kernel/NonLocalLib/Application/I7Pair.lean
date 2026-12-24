module

public import NonLocalLib.Application.I7
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.ProjectedControl
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace InnerProductSpace

namespace NonLocalLib.Application.I7.Approximation

/-!
# I7 · Primal and adjoint Galerkin equations

E is the zero-exterior fractional energy space with inner product (8).
J is restriction to the L² tracking space. F is the Riesz representative
of the full background load, which need not belong to the pivot space.
-/

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E] [CompleteSpace H]
    (J : E →L[ℝ] H) (F : E) (y : H)
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {α : ℝ}

def state (z : H) := F + J.adjoint z

def adjointState (z : H) := J.adjoint (J (state J F z) - y)

def discrete (z : H) := V.starProjection (state J F z)

def dual (z : H) := V.starProjection (J.adjoint (J (discrete J F V z) - y))

def response : H →L[ℝ] H := J.comp (V.starProjection.comp J.adjoint)

def tracking (α : ℝ) (z : H) := ‖J (discrete J F V z) - y‖^2/2 + α/2*‖z‖^2

def exactCost (α : ℝ) (z : H) := ‖J (state J F z) - y‖^2/2 + α/2*‖z‖^2

theorem weak (z : H) :
    discrete J F V z ∈ V ∧ dual J F y V z ∈ V ∧ ∀ x ∈ V,
      ⟪discrete J F V z,x⟫ = ⟪F,x⟫ + ⟪z,J x⟫ ∧
      ⟪dual J F y V z,x⟫ = ⟪J (discrete J F V z) - y,J x⟫ := by
  refine ⟨V.starProjection_apply_mem _,V.starProjection_apply_mem _,fun x hx => ⟨?_,?_⟩⟩
  · have e := V.starProjection_inner_eq_zero (state J F z) x hx
    rw [inner_sub_left,sub_eq_zero] at e
    rw [discrete,← e,state,inner_add_left,J.adjoint_inner_left]
  have e := V.starProjection_inner_eq_zero (J.adjoint (J (discrete J F V z) - y)) x hx
  rw [inner_sub_left,sub_eq_zero] at e
  rw [dual,← e,J.adjoint_inner_left]

theorem symmetry : (response J V).IsSymmetric := by
  intro z w
  change ⟪J (V.starProjection (J.adjoint z)),w⟫ =
    ⟪z,J (V.starProjection (J.adjoint w))⟫
  rw [← J.adjoint_inner_right,← J.adjoint_inner_left]
  exact V.starProjection_isSymmetric _ _

theorem bound : ‖response J V‖ ≤ ‖J‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro z
  rw [sq,mul_assoc]
  exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((V.norm_starProjection_apply_le (J.adjoint z)).trans
      ((J.adjoint.le_opNorm _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])))
      (norm_nonneg _))

def shift := y - J (V.starProjection F)

theorem affine (z : H) :
    response J V z - shift J F y V = J (discrete J F V z) - y := by
  change J (V.starProjection (J.adjoint z)) - (y - J (V.starProjection F)) =
    J (V.starProjection (F + J.adjoint z)) - y
  rw [map_add,map_add]
  abel

theorem costShift (C : Set H) (z : H) :
    IsMinOn (tracking J F y V α) C z ↔
      IsMinOn (cost (response J V) (shift J F y V) α) C z := by
  simp only [isMinOn_iff,cost,affine,tracking]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor <;> intro h <;> linarith only [h]

theorem vi {C : Set H} (cl : IsClosed C) (cv : Convex ℝ C) (ha : 0 < α)
    {z : H} (hz : z ∈ C) (opt : IsMinOn (tracking J F y V α) C z)
    {w : H} (hw : w ∈ C) : 0 ≤ ⟪J (dual J F y V z) + α • z,w-z⟫ := by
  have h := (minimum_iff _ _ α cl cv ha hz).mp ((costShift J F y V C z).mp opt) w hw
  have e : ⟪response J V z - shift J F y V,response J V (w-z)⟫ =
      ⟪J (dual J F y V z),w-z⟫ := by
    rw [affine]
    exact (symmetry J V (J (discrete J F V z)-y) (w-z)).symm
  rw [e] at h
  rwa [inner_add_left,real_inner_smul_left]

theorem unique {C : Set H} (ne : C.Nonempty) (cl : IsClosed C) (cv : Convex ℝ C)
    (ha : 0 < α) :
    ∃! z, z ∈ C ∧ IsMinOn (tracking J F y V α) C z := by
  simp_rw [costShift]
  exact existsUnique_minimum _ _ _ ne cl cv ha

omit [CompleteSpace H] in
theorem projection {z p : H} (ha : 0 < α)
    (h : 0 ≤ ⟪p + α • z,W.starProjection z - z⟫) :
    ‖W.starProjection z - z‖ ≤ ‖p - W.starProjection p‖ / α ∧
    ‖p + α • z - W.starProjection (p + α • z)‖ ≤ 2 * ‖p - W.starProjection p‖ := by
  let d := W.starProjection z - z
  have orth (q : H) : ⟪W.starProjection q,d⟫ = 0 := by
    unfold d
    rw [real_inner_comm,← neg_sub,inner_neg_left,
      W.starProjection_inner_eq_zero _ _ (W.starProjection_apply_mem q),neg_zero]
  have g : ⟪z,d⟫ = -‖d‖^2 := by
    have e : ⟪W.starProjection z - z,d⟫ = ‖d‖^2 := real_inner_self_eq_norm_sq d
    rw [inner_sub_left,orth] at e
    linarith
  have j := real_inner_le_norm (p-W.starProjection p) d
  rw [inner_sub_left,orth,sub_zero] at j
  change 0 ≤ ⟪p + α • z,d⟫ at h
  rw [inner_add_left,real_inner_smul_left,g] at h
  have u : α * ‖d‖ ≤ ‖p-W.starProjection p‖ := by
    rcases (norm_nonneg d).eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ e
    linarith only [j,h]
  refine ⟨(le_div_iff₀ ha).mpr ((mul_comm _ _).le.trans u),?_⟩
  rw [map_add,map_smul,add_sub_add_comm,← smul_sub,two_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul_of_nonneg ha.le,norm_sub_rev]
  exact u

variable {z w : H} {C : Set H}

omit [CompleteSpace H] in
theorem projectedClosed (W : Submodule ℝ H) [W.HasOrthogonalProjection] :
    IsClosed (W : Set H) := by
  have e : (W : Set H) = {u | W.starProjection u = u} :=
    Set.ext fun _ => Submodule.starProjection_eq_self_iff.symm
  rw [e]
  exact isClosed_eq W.starProjection.continuous continuous_id

theorem control (cl : IsClosed C) (cv : Convex ℝ C)
    (preserve : ∀ z ∈ C, W.starProjection z ∈ C) (ha : 0 < α)
    (hz : z ∈ C) (hw : w ∈ C ∩ (W : Set H))
    (exactOpt : IsMinOn (exactCost J F y α) C z)
    (discOpt : IsMinOn (tracking J F y V α) (C ∩ (W : Set H)) w)
    {R : ℝ}
    (trial : ‖J (adjointState J F y z) - W.starProjection (J (adjointState J F y z))‖ / α ≤ R)
    (grad : 2 * ‖J (adjointState J F y z) - W.starProjection (J (adjointState J F y z))‖ ≤ R)
    (primal : ‖J (discrete J F V z) - J (state J F z)‖ ≤ R)
    (adj : ‖J (V.starProjection (adjointState J F y z)) - J (adjointState J F y z)‖ ≤ R) :
    ‖w-z‖ ≤ costFactor α (‖J‖^2) * R := by
  have ht : IsMinOn (tracking J F y ⊤ α) C z := by
    simpa only [isMinOn_iff,tracking,exactCost,discrete,Submodule.starProjection_top,ContinuousLinearMap.id_apply]
      using exactOpt
  have first (r : H) (hr : r ∈ C) : 0 ≤ ⟪J (adjointState J F y z) + α • z,r-z⟫ := by
    simpa only [dual,discrete,adjointState,Submodule.starProjection_top,
      ContinuousLinearMap.id_apply] using vi J F y ⊤ cl cv ha hz ht hr
  have second := vi J F y V (cl.inter (projectedClosed W)) (cv.inter W.convex)
    ha hw discOpt (w := W.starProjection z) ⟨preserve _ hz,W.starProjection_apply_mem _⟩
  have h := projection ha (first _ (preserve _ hz))
  refine projected_rate (response J V) (symmetry J V) ha hw.2
    0 (shift J F y V) (J (state J F z) - J (V.starProjection F))
    (first _ hw.1) ?_ (bound J V) (h.1.trans trial) (h.2.trans grad) ?_ ?_
  · rw [zero_add,affine]
    exact second
  · have e : response J V z - (J (state J F z) - J (V.starProjection F)) =
        J (discrete J F V z) - J (state J F z) := by
      simp only [response,ContinuousLinearMap.comp_apply,discrete,state,map_add]
      abel
    rwa [zero_add,e]
  · rw [shift,sub_sub_sub_cancel_right]
    exact adj

theorem stateControl :
    ‖discrete J F V w - state J F z‖ ≤
    ‖J‖*‖w-z‖ + ‖state J F z - discrete J F V z‖ := by
  have e : discrete J F V w - state J F z =
      V.starProjection (J.adjoint (w-z)) + (discrete J F V z - state J F z) := by
    simp only [discrete,state,map_sub,map_add]
    abel
  rw [e,norm_sub_rev (state J F z)]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (V.norm_starProjection_apply_le _).trans
    ((J.adjoint.le_opNorm _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map]))

#print axioms control
#print axioms stateControl

end NonLocalLib.Application.I7.Approximation
end
