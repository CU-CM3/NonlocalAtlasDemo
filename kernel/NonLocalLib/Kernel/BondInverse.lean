module

public import NonLocalLib.Kernel.BondSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion on constrained bond spaces

The continuous solution operator on ambient L² is obtained from the
complete graph using its state projection as observation. The diagonal
of the bilinear form is physically the energy. The dual norm is expressed
as the least nonnegative constant testing against all energy vectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Topology
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondGraph

open BondScale Isotropic Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S T : Set E} {u v f : E → ℝ} {k : ℝ → ℝ} {δ C : ℝ} {mean : Prop}

local notation "X" => Lp ℝ 2 (volume : Measure E)

structure Weak (S T : Set E) (mean : Prop) (k : ℝ → ℝ) (δ : ℝ) (f u : E → ℝ) : Prop
    extends Admissible S T mean k δ u where
  equation : ∀ v, Admissible S T mean k δ v → bilinear S k δ u v = ∫ x in T, f x * v x

def Solver (S T : Set E) (mean : Prop) (k : ℝ → ℝ) (δ : ℝ) (A : X →L[ℝ] X) : Prop :=
  ∀ f : X, (∃ u, Weak S T mean k δ f u ∧ ⇑(A f) =ᵐ[volume] u) ∧
    ∀ u, Weak S T mean k δ f u → ⇑(A f) =ᵐ[volume] u

def Poincare (S T : Set E) (mean : Prop) (k : ℝ → ℝ) (δ C : ℝ) : Prop :=
  ∀ u, Admissible S T mean k δ u → mass u ≤ C * form S S u k δ

theorem control (s : MeasurableSet S) (t : MeasurableSet T) (p : Profile E k)
    (h : 0 < δ) (pc : Poincare S T mean k δ C) {finite : volume T ≠ ⊤}
    (a : space S T mean finite k δ) : ‖observe _ a‖ ^ 2 ≤ C * operator _ a a := by
  obtain ⟨v, hv, eq⟩ := to_admissible s t p h a
  rw [form_apply s p h hv hv eq eq, BondScale.diagonal, lp_eq hv.square eq, hv.square.norm_sq]
  exact pc v hv

theorem observation_eq (t : MeasurableSet T) (f : X)
    (hv : Admissible S T mean k δ v) {a : X} (eq : ⇑a =ᵐ[volume] v) :
    ⟪f, a⟫ = ∫ x in T, f x * v x := by
  rw [L2.inner_def, ← integral_indicator t]
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [Real.inner_apply, hx]
  by_cases inside : x ∈ T
  · rw [indicator_of_mem inside, mul_comm]
  · rw [indicator_of_notMem inside, hv.outside x inside, mul_zero]

theorem inverse (s : MeasurableSet S) (t : MeasurableSet T)
    (finite : volume T ≠ ⊤) (p : Profile E k) (h : 0 < δ)
    (pos : 0 ≤ C) (pc : Poincare S T mean k δ C) :
    ∃ A : X →L[ℝ] X, ‖A‖ ≤ C ∧ Solver S T mean k δ A := by
  let W := space S T mean finite k δ
  let _ : CompleteSpace W := (space_closed S t mean finite k δ).completeSpace_coe
  have bound (a : W) : ‖observe W a‖ ^ 2 ≤ C * operator W a a := control s t p h pc a
  have co := operator_coercive W pos bound
  refine ⟨pivotSolution (observe W) (operator W) co,
    pivotSolution_norm_le _ _ co pos bound, fun f => ?_⟩
  let x := solve (operator W) co (pivotLoad (observe W) f)
  constructor
  · obtain ⟨w, hw, eq⟩ := to_admissible s t p h x
    refine ⟨w, ⟨hw, fun v hv => ?_⟩, eq⟩
    obtain ⟨a, ha⟩ := of_admissible s p h finite hv
    rw [← form_apply s p h hw hv eq ha, ← observation_eq t f hv ha]
    exact pivotSolution_apply (observe W) (operator W) co f a
  · intro u hu
    obtain ⟨a, ha⟩ := of_admissible s p h finite hu.toAdmissible
    have eq : a = x := by
      apply eq_solve (operator W) co (pivotLoad (observe W) f)
      intro b
      obtain ⟨v, hv, hb⟩ := to_admissible s t p h b
      change operator W a b = ⟪f, observe W b⟫
      rw [form_apply s p h hu.toAdmissible hv ha hb, observation_eq t f hv hb]
      exact hu.equation v hv
    change ⇑(observe W x) =ᵐ[volume] u
    rw [← eq]
    exact ha

/-- The energy norm of a representative, evaluated on the two-point diagonal. -/
def seminorm (S : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) :=
  Real.sqrt (form S S u k δ)

theorem seminorm_eq (s : MeasurableSet S) (p : Profile E k)
    (h : 0 < δ) (hu : Square u) (i : FiniteEnergy S u k δ) :
    seminorm S k δ u = ‖((finite_iff_gradient s p h hu).mp i).toLp _‖ := by
  rw [seminorm, ← BondScale.diagonal, bilinear_inner s p h hu hu i i,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem seminorm_square (s : MeasurableSet S) (p : Profile E k)
    (h : 0 < δ) (hu : Square u) (i : FiniteEnergy S u k δ) :
    seminorm S k δ u ^ 2 = form S S u k δ := by
  rw [seminorm_eq s p h hu i, ← real_inner_self_eq_norm_sq,
    ← bilinear_inner s p h hu hu i i, BondScale.diagonal]

theorem cauchy (s : MeasurableSet S) (p : Profile E k) (h : 0 < δ)
    (hu : Admissible S T mean k δ u) (hv : Admissible S T mean k δ v) :
    |bilinear S k δ u v| ≤ seminorm S k δ u * seminorm S k δ v := by
  rw [bilinear_inner s p h hu.square hv.square hu.finite hv.finite,
    seminorm_eq s p h hu.square hu.finite, seminorm_eq s p h hv.square hv.finite,
    ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem Weak.dual_norm (a : Weak S T mean k δ f u)
    (s : MeasurableSet S) (p : Profile E k) (h : 0 < δ) :
    IsLeast {B : ℝ | 0 ≤ B ∧ ∀ v, Admissible S T mean k δ v →
      |∫ x in T, f x * v x| ≤ B * seminorm S k δ v} (seminorm S k δ u) := by
  refine ⟨⟨Real.sqrt_nonneg _, fun v hv => ?_⟩, ?_⟩
  · rw [← a.equation v hv]
    exact cauchy s p h a.toAdmissible hv
  · intro B hB
    rcases (show 0 ≤ seminorm S k δ u from Real.sqrt_nonneg _).eq_or_lt with z | pos
    · exact z.ge.trans hB.1
    · apply le_of_mul_le_mul_right _ pos
      rw [← sq, seminorm_square s p h a.square a.finite, ← BondScale.diagonal,
        a.equation u a.toAdmissible]
      exact (le_abs_self _).trans (hB.2 u a.toAdmissible)

end NonLocalLib.Kernel.BondGraph
