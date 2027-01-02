module

public import NonLocalLib.Application.P4Minimizers
public import NonLocalLib.Application.P4Operator

/-!
# P4 — static volume-constrained peridynamic equilibrium

The body s includes the interaction region. The statement concerns the
two pure constraints. All prescribed values are volume data, taken almost
everywhere. Traces are represented by lifts and the free quotient by its
orthogonal section. No splitting into a fixed field plus a rigid motion
is assumed for general boundary data.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set Kernel.DualWork
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

-- claim: P4-result-1@2
/-- Published version, pp. 197–206, Lemma 1 and Theorems 2 and 3.
Precise static formulation with a measurable constraint, an interior
anchor in the displacement problem and balance in the traction problem.
The potential starts from (9). Its derivative uses the two endpoint
forces of (12). FixedLaw and FreeLaw include (16), (23), (24),
minimality, uniqueness in the appropriate space and the dual estimates.
The domain hypotheses used below do not require an interior cone. -/
theorem volume_equilibrium (H : Coefficients s w κ η) (hs : IsConnected s) :
    (∀ u, PhysicalSpace s w κ η u ↔ MemLp u 2 (dom s)) ∧
    (∀ u : Fields s, Integrable (strain9 w κ η u) (dom s) ∧
      (∫ x in s, strain9 w κ η u x) = work18 w κ η u u / 2) ∧
    (∀ (F : Fields s →ₗ[ℝ] ℝ) (u v : Fields s),
      HasDerivAt (fun t : ℝ => total11 w κ η F (u + t • v))
        (loadOn s (negativeL s w κ η u) v - F v) 0) ∧
    (∃ A : Fields s →L[ℝ] Fields s,
      (∀ u, (A u : V → V) =ᵐ[dom s] negativeL s w κ η u) ∧
      (∀ u v, ⟪A u,v⟫ = work18 w κ η u v) ∧
      (∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫) ∧
      (∀ u, 0 ≤ ⟪A u,u⟫) ∧
      LinearMap.ker A.toLinearMap = (rigidMap H.rows.bounded).range) ∧
    (∀ (I : Set V) (hi : I ⊆ s) (b : V → V), MemLp b 2 (dom (s \ I)) →
      ((interior I).Nonempty →
        (∀ v : Fields s, fixedOn I v → testable (s \ I) b v) ∧
        BddAbove (ratios (fixedSpace hi) (size18 w κ η) (loadOn (s \ I) b))) ∧
      (∀ g : V → V, MemLp g 2 (dom I) →
        FreeData s I b g ∧
        BddAbove (ratios (balanced H.rows.bounded) (size18 w κ η) (freeLoad I b g)))) ∧
    FixedLaw s w κ η ∧ FreeLaw s w κ η H.rows.bounded :=
  ⟨physical_iff H hs.nonempty,strain_energy H hs.nonempty,total_derivative H hs.nonempty,
    realized_operator H hs,
    fun _ hi _ hb => ⟨fun ho => square_body H hs hi ho hb,
      fun _ hg => square_traction H hs hi hb hg⟩,
    fixed_law H hs,free_law H hs⟩

#print axioms volume_equilibrium

end NonLocalLib.Application.P4.Body
