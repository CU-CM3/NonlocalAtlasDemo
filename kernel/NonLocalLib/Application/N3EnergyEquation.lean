module

public import NonLocalLib.Application.N3EnergyModel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The variational Neumann equation and its dual norm

Tao, Tian and Du, Applied Mathematics and Computation 305
(2017), p. 285, Proposition 2.2 as recorded in the Atlas.
The interval, scaled monotone profile, and closed complement
are explicit. We construct the continuous solution operator
on the energy space, prove uniqueness as an L² equivalence
class, and identify the norm with the actual dual norm.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


open NonLocalLib.Kernel.Variational

variable {k : ℝ → ℝ} {δ : ℝ} {R : gradSpace k δ →L[ℝ] Y}

/-- Equation (12) on exactly the states of finite energy and
zero mean, quantified over all such tests. -/
def Equation (k : ℝ → ℝ) (δ : ℝ) (f u : Y) : Prop :=
  Member k δ u ∧ ∀ v : Y, Member k δ v →
    bilinear J k δ u v = ∫ x in J, f x * v x

theorem load_pairing (f : Y) (v : gradSpace k δ) :
    pivotLoad R f v = ∫ x in J, f x * R v x := by
  change ⟪f, R v⟫ = _
  rw [L2.inner_def]
  simp only [Real.inner_apply]

theorem Realizes.norm (h : Realizes k δ R) (x : gradSpace k δ) :
    Real.sqrt (bilinear J k δ (R x) (R x)) = ‖x‖ := by
  rw [← h.pairing,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem Realizes.equation_iff [CompleteSpace (gradSpace k δ)]
    (h : Realizes k δ R) (f : Y) (u : gradSpace k δ) :
    Equation k δ f (R u) ↔ InnerProductSpace.toDual ℝ _ u = pivotLoad R f := by
  constructor
  · intro hu
    ext v
    rw [InnerProductSpace.toDual_apply_apply, h.pairing, load_pairing]
    exact hu.2 (R v) ((h.states _).mpr ⟨v,rfl⟩)
  · intro hu
    refine ⟨(h.states _).mpr ⟨u,rfl⟩,fun v hv => ?_⟩
    obtain ⟨x,rfl⟩ := (h.states v).mp hv
    rw [← h.pairing, ← InnerProductSpace.toDual_apply_apply, hu, load_pairing]

theorem Realizes.solve [CompleteSpace (gradSpace k δ)]
    (h : Realizes k δ R) :
    ∃ A : Y →L[ℝ] gradSpace k δ, ∀ f : Y,
      Equation k δ f (R (A f)) ∧
      (∀ u : Y, Equation k δ f u → u = R (A f)) ∧
      Real.sqrt (bilinear J k δ (R (A f)) (R (A f))) = ‖pivotLoad R f‖ ∧
      ‖A f‖ ≤ ‖A‖ * ‖f‖ := by
  let D := InnerProductSpace.toDual ℝ (gradSpace k δ)
  let A := D.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L pivotLoad R
  refine ⟨A, fun f => ?_⟩
  have he : D (A f) = pivotLoad R f := D.apply_symm_apply _
  refine ⟨(h.equation_iff f _).mpr he, ?_, ?_, A.le_opNorm _⟩
  · intro u hu
    obtain ⟨x,rfl⟩ := (h.states u).mp hu.1
    exact congrArg R (D.injective (((h.equation_iff f x).mp hu).trans he.symm))
  · rw [h.norm, ← he, D.norm_map]

-- claim: N3-p2-2@1
/-- Proposition 2.2 on (0,1) for the Atlas profile (6).
For any closed subspace V disjoint from the constants the
two-point form controls the full norm on its finite-energy
part. The mean-zero energy space is Hilbert and has a unique
solution to (12) with the exact energy/dual norm equality.
The load may be any L² function, hence in particular every
compatible load. Testing on mean-zero states removes its
constant part. No multidimensional assertion is made. -/
theorem well_posed (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) (hd : 0 < δ) :
    (∀ V : Submodule ℝ Y, IsClosed (V : Set Y) → AvoidsConstants V →
      ∃ C : ℝ, 0 < C ∧ ∀ u ∈ V, FiniteBonds k δ u →
        ‖u‖ ^ 2 + bilinear J k δ u u ≤ C * bilinear J k δ u u) ∧
    CompleteSpace (gradSpace k δ) ∧
    ∃ R : gradSpace k δ →L[ℝ] Y, Realizes k δ R ∧
    ∃ A : Y →L[ℝ] gradSpace k δ, ∀ f : Y,
      Equation k δ f (R (A f)) ∧
      (∀ u : Y, Equation k δ f u → u = R (A f)) ∧
      Real.sqrt (bilinear J k δ (R (A f)) (R (A f))) = ‖pivotLoad R f‖ ∧
      ‖A f‖ ≤ ‖A‖ * ‖f‖ := by
  let _ : CompleteSpace (gradSpace k δ) := energy_complete p mono hd
  obtain ⟨R,h⟩ := energy_model p mono hd
  exact ⟨coercivity p mono hd, energy_complete p mono hd,R,h,h.solve⟩

#print axioms well_posed

end NonLocalLib.Application.N3.Energy
