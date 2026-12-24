module

public import NonLocalLib.Kernel.SourceForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse and Galerkin solutions for source-restricted volume forms

The graph norm uses both orientations of all bonds. The weak form
uses just the bonds starting at a point of the given region. Their
two energies differ by a factor of at most two. Thus the same graph
space supports the physical solution and its conforming discretizations.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.SourceForm

open BondScale BondGraph Isotropic Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {δ C a c : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

/-- One constant for all admissible representatives at a given horizon. -/
def Estimate (Ω : Set E) (k : ℝ → ℝ) (δ C : ℝ) : Prop :=
  ∀ u, Trial Ω k δ u → mass u ≤ C * ballForm Ω u k δ

theorem control (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (est : Estimate Ω k δ C) {finite : volume Ω ≠ ⊤}
    (x : space univ Ω False finite k δ) :
    ‖observe _ x‖ ^ 2 ≤ C * sourceOperator s finite k δ x x := by
  obtain ⟨u, hu, eq⟩ := to_admissible MeasurableSet.univ s p h x
  rw [source_apply s p h hu hu eq eq, diagonal, lp_eq hu.square eq, hu.square.norm_sq]
  exact est u ⟨hu.square, hu.outside, density_integrable s p h hu.square hu.finite⟩

theorem coercive (core : Core k a c) (s : MeasurableSet Ω) (finite : volume Ω ≠ ⊤)
    (p : Profile E k) (h : 0 < δ) (pos : 0 ≤ C) (est : Estimate Ω k δ C) :
    IsCoercive (sourceOperator s finite k δ) := by
  have large : 0 < C + 2 := by positivity
  refine ⟨(C + 2)⁻¹, inv_pos.mpr large, fun x => ?_⟩
  rw [mul_assoc, ← sq, graph_norm, inv_mul_le_iff₀ large]
  linarith only [control s p h est x, (source_equivalence core s p h x).2]

/-- A bounded inverse representing the physical weak equation for every
ambient load, with uniqueness in L². The exterior load is ignored. -/
def Solver (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (A : X →L[ℝ] X) : Prop :=
  ∀ f : X, (∃ u, Solution Ω k δ f u ∧ ⇑(A f) =ᵐ[volume] u) ∧
    ∀ u, Solution Ω k δ f u → ⇑(A f) =ᵐ[volume] u

theorem inverse (core : Core k a c) (s : MeasurableSet Ω) (finite : volume Ω ≠ ⊤)
    (p : Profile E k) (h : 0 < δ) (pos : 0 ≤ C) (est : Estimate Ω k δ C) :
    ∃ A : X →L[ℝ] X, ‖A‖ ≤ C ∧ Solver Ω k δ A := by
  let W := space univ Ω False finite k δ
  let _ : CompleteSpace W := (space_closed univ s False finite k δ).completeSpace_coe
  let B := sourceOperator s finite k δ
  have co := coercive core s finite p h pos est
  refine ⟨pivotSolution (observe W) B co,
    pivotSolution_norm_le _ _ co pos (control s p h est), fun f => ?_⟩
  let x := solve B co (pivotLoad (observe W) f)
  constructor
  · obtain ⟨w, hw, eq⟩ := to_admissible MeasurableSet.univ s p h x
    refine ⟨w, ⟨(trial_iff core s p h).mpr hw, fun v hv => ?_⟩, eq⟩
    have hv' := (trial_iff core s p h).mp hv
    obtain ⟨b, hb⟩ := of_admissible MeasurableSet.univ p h finite hv'
    rw [← source_apply s p h hw hv' eq hb, ← observation_eq s f hv' hb]
    exact pivotSolution_apply (observe W) B co f b
  · intro u hu
    have hu' := (trial_iff core s p h).mp hu.toTrial
    obtain ⟨a, ha⟩ := of_admissible MeasurableSet.univ p h finite hu'
    have eq : a = x := by
      apply eq_solve B co (pivotLoad (observe W) f)
      intro b
      obtain ⟨v, hv, hb⟩ := to_admissible MeasurableSet.univ s p h b
      change sourceOperator s finite k δ a b = ⟪f, observe W b⟫
      rw [source_apply s p h hu' hv ha hb, observation_eq s f hv hb]
      exact hu.weak _ ((trial_iff core s p h).mpr hv)
    change ⇑(observe W x) =ᵐ[volume] u
    rw [← eq]
    exact ha

variable {finite : volume Ω ≠ ⊤}

/-- Membership as an L² class in a conforming graph subspace. -/
def Represents (W : Submodule ℝ (space univ Ω False finite k δ)) (v : E → ℝ) : Prop :=
  ∃ x : W, ⇑(observe _ x.val) =ᵐ[volume] v

/-- Conforming Galerkin problem, including the physical integral equation
on all admissible test representatives in the graph subspace. -/
structure Discrete (W : Submodule ℝ (space univ Ω False finite k δ))
    (f u : E → ℝ) : Prop extends Trial Ω k δ u where
  member : Represents W u
  weak : ∀ v, Trial Ω k δ v → Represents W v →
    sourceBilinear Ω k δ u v = ∫ x in Ω, f x * v x

/-- Energy bound and uniqueness for an arbitrary complete trial subspace.
The subspace inherits the pivot inequality without a mesh constant. -/
theorem galerkin_energy {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (J : H →L[ℝ] G)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (co : IsCoercive B) (pos : 0 ≤ C)
    (bound : ∀ x, ‖J x‖ ^ 2 ≤ C * B x x)
    (W : Submodule ℝ H) [CompleteSpace W] (f : G) :
    ∃ x : W, (∀ y : W, B x.val y.val = ⟪f, J y.val⟫) ∧ B x.val x.val ≤ C * ‖f‖ ^ 2 ∧
      ∀ v : W, (∀ y : W, B v.val y.val = ⟪f, J y.val⟫) → v = x := by
  let R := B.bilinearComp W.subtypeL W.subtypeL
  let T := J.comp W.subtypeL
  have hr := coerciveOn B co W
  let x := solve R hr (pivotLoad T f)
  refine ⟨x, fun y => pivotSolution_apply T R hr f y, ?_, ?_⟩
  · have state : ‖T x‖ ≤ C * ‖f‖ :=
      ((pivotSolution T R hr).le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (pivotSolution_norm_le T R hr pos (fun v => bound v.val)) (norm_nonneg _))
    change R (solve R hr (pivotLoad T f)) x ≤ _
    rw [pivotSolution_apply]
    apply (real_inner_le_norm _ _).trans
    rw [sq, ← mul_assoc, mul_comm (C * ‖f‖)]
    exact mul_le_mul_of_nonneg_left state (norm_nonneg _)
  · exact fun _ hv => eq_solve R hr (pivotLoad T f) hv

theorem discrete (core : Core k a c) (s : MeasurableSet Ω) (p : Profile E k)
    (h : 0 < δ) (pos : 0 ≤ C) (est : Estimate Ω k δ C)
    (W : Submodule ℝ (space univ Ω False finite k δ)) [CompleteSpace W] (f : X) :
    ∃ u, Discrete W f u ∧ ballForm Ω u k δ ≤ C * ‖f‖ ^ 2 ∧
      ∀ v, Discrete W f v → u =ᵐ[volume] v := by
  obtain ⟨x, weak, bound, unique⟩ := galerkin_energy (observe _)
    (sourceOperator s finite k δ) (coercive core s finite p h pos est) pos
    (control s p h est) W f
  obtain ⟨u, hu, eq⟩ := to_admissible MeasurableSet.univ s p h x.val
  have trial := (trial_iff core s p h).mpr hu
  refine ⟨u, ⟨trial, ⟨x, eq⟩, ?_⟩, ?_, ?_⟩
  · rintro v hv ⟨y, hy⟩
    have hv' := (trial_iff core s p h).mp hv
    rw [← source_apply s p h hu hv' eq hy, ← observation_eq s f hv' hy]
    exact weak y
  · rw [← diagonal, ← source_apply s p h hu hu eq eq]
    exact bound
  · intro v hv
    obtain ⟨y, hy⟩ := hv.member
    have hv' := (trial_iff core s p h).mp hv.toTrial
    have id : y = x := by
      apply unique
      intro z
      obtain ⟨w, hw, hz⟩ := to_admissible MeasurableSet.univ s p h z.val
      rw [source_apply s p h hv' hw hy hz, observation_eq s f hw hz]
      exact hv.weak _ ((trial_iff core s p h).mpr hw) ⟨z, hz⟩
    rw [id] at hy
    exact eq.symm.trans hy

end NonLocalLib.Kernel.SourceForm
