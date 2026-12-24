module

public import NonLocalLib.Application.M7Extension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import NonLocalLib.Application.M7Minimum
public import NonLocalLib.Kernel.CellBox
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.M7.Phases

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.WeakMinimum

/-!
# M7 · Existence for the time-discrete mass-constrained inequality

The penalty depends on the displacement from the old field. Its constant
term drops out of the minimization. No step restriction and no strict
positivity of the gap are required.
-/

variable {X E : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Phases μ ν E)

theorem geometry [IsFiniteMeasure μ] (m : ℝ) :
    IsClosed (feasible μ m) ∧ Convex ℝ (feasible μ m) := by
  let a : Phase μ := (memLp_const (1 : ℝ)).toLp _
  let d : StrongDual ℝ (Phase μ) := innerSL ℝ a
  have e : feasible μ m = box μ (-1) 1 ∩ (d ⁻¹' {m}) := by
    have i (z : Phase μ) : d z = ∫ x, z x ∂μ := by
      change ⟪a,z⟫ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      have ea : ∀ᵐ x ∂μ, a x = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
      filter_upwards [ea] with x hx
      simp only [hx,Real.inner_apply,one_mul]
    ext z
    simp only [feasible,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_singleton_iff,i]
  rw [e]
  exact ⟨(box_closed μ _ _).inter (isClosed_singleton.preimage d.continuous),
    (box_convex μ _ _).inter ((convex_singleton m).linear_preimage d.toLinearMap)⟩

def penalty : Phase μ →L[ℝ] Phase μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSesqForm L.D).comp L.D

def kernel : Phase μ →L[ℝ] Phase μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ (Phase μ))).comp L.C

def localTerm (τ : ℝ) : Phase μ →L[ℝ] Phase μ →L[ℝ] ℝ :=
  let a : Phase μ →L[ℝ] Phase μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ (Phase μ))).comp L.A
  a + τ⁻¹ • L.penalty

theorem local_apply (τ : ℝ) (u v : Phase μ) :
    L.localTerm τ u v = ⟪L.A u,v⟫ + τ⁻¹ * ⟪L.D u,L.D v⟫ := rfl

theorem local_sym (τ : ℝ) (u v : Phase μ) :
    L.localTerm τ u v = L.localTerm τ v u := by
  rw [local_apply,local_apply,L.weight_symm u v,real_inner_comm (L.D v) (L.D u)]

theorem local_pos {τ : ℝ} (τp : 0 < τ) (gap : ∀ᵐ x ∂μ, 0 ≤ L.ξ x) (z : Phase μ) :
    0 ≤ L.localTerm τ z z := by
  rw [local_apply,real_inner_self_eq_norm_sq]
  have l := L.lower gap z
  rw [zero_mul] at l
  exact add_nonneg l (mul_nonneg (inv_nonneg.mpr τp.le) (sq_nonneg _))

theorem rewriteEnergy (τ : ℝ) (old u : Phase μ) :
    L.energy old τ u =
      ((L.localTerm τ - L.kernel) u u / 2 - (τ⁻¹ • L.penalty old) u)
        + τ⁻¹ * ‖L.D old‖^2 / 2 := by
  change ⟪L.A u - L.C u,u⟫ / 2 + τ⁻¹ * ‖L.D (u-old)‖^2 / 2 =
    ((L.localTerm τ u u - ⟪L.C u,u⟫) / 2 - τ⁻¹ * ⟪L.D old,L.D u⟫) + _
  rw [map_sub,norm_sub_sq_real,inner_sub_left,local_apply,real_inner_self_eq_norm_sq,
    real_inner_comm (L.D old) (L.D u)]
  ring

-- claim: M7-result-2@1
/-- Theorem 3.4 and Proposition 3.1. The admissible set is the actual
L² box at fixed mass. The harmonic extension has the exterior equation
and Poincaré property. An L¹ interaction suffices for the quadratic
compactness argument. The same state minimizes (3.5) up to its fixed
additive constant and satisfies the variational inequality (Qᵏ). -/
theorem existence [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [TopologicalSpace.SeparableSpace (Phase μ)] {τ m : ℝ} {old : Phase μ}
    (x : L.Exterior) (τp : 0 < τ) (gap : ∀ᵐ x ∂μ, 0 ≤ L.ξ x)
    (admissible : old ∈ feasible μ m) :
    ∃ u, IsMinOn (L.energy old τ) (feasible μ m) u ∧ L.Q (feasible μ m) old τ u := by
  obtain ⟨closed,conv⟩ := geometry (μ := μ) m
  obtain ⟨u,hu,opt,test⟩ := stepExists admissible closed conv (fun z hz => norm_bound hz)
    (L.localTerm τ) L.kernel (τ⁻¹ • L.penalty old) (L.local_sym _) L.symmetry
    (L.local_pos τp gap) (L.quadratic_weak (L.maximumPrinciple x))
  refine ⟨u,?_,hu,?_⟩
  · intro v hv
    change L.energy old τ u ≤ L.energy old τ v
    rw [L.rewriteEnergy,L.rewriteEnergy]
    exact add_le_add (opt hv) le_rfl
  intro v hv
  have h := test v hv
  change τ⁻¹ * ⟪L.D old,L.D (v-u)⟫ ≤
    L.localTerm τ u (v-u) - ⟪L.C u,v-u⟫ at h
  rw [local_apply] at h
  rw [inner_sub_left,map_sub L.D u old,inner_sub_left]
  linarith only [h]

#print axioms existence

end NonLocalLib.Application.M7.Phases
end
