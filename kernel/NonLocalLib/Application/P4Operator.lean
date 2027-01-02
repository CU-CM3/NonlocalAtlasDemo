module

public import NonLocalLib.Application.P4Strong

/-!
# P4 — the bounded L² operator and its kernel

Identify the Riesz representative against every test, then localize. Thus
the physical row integrals themselves represent an L² field. The kernel
consists exactly of translations and infinitesimal rotations.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

open InnerProductSpace

/-- Vanishing energy identifies exactly the rigid fields in L². -/
theorem rigid_iff (H : Coefficients s w κ η) (hs : IsConnected s) (u : Fields s) :
    work18 w κ η u u = 0 ↔ u ∈ (rigidMap H.rows.bounded).range := by
  constructor
  · intro he
    have hz : (u : V → V) ∈ Z18 s w κ η :=
      ⟨(physical_iff H hs.nonempty _).mpr (Lp.memLp u),by
        rw [← work_root H hs.nonempty,he,Real.sqrt_zero]⟩
    rw [Z18_eq H hs.nonempty] at hz
    obtain ⟨a,ha⟩ := zero_is_rigid H.extend hs hz
    exact ⟨a,Lp.ext ((MemLp.coeFn_toLp (rigid_mem H.rows.bounded a)).trans ha.symm)⟩
  rintro ⟨a,rfl⟩
  exact rigid_work H hs _ a

/-- Realize (12) as a continuous symmetric positive semidefinite operator,
with no assumption that the integral formula already maps into L². -/
theorem realized_operator (H : Coefficients s w κ η) (hs : IsConnected s) :
    ∃ A : Fields s →L[ℝ] Fields s,
      (∀ u, (A u : V → V) =ᵐ[dom s] negativeL s w κ η u) ∧
      (∀ u v, ⟪A u,v⟫ = work18 w κ η u v) ∧
      (∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫) ∧
      (∀ u, 0 ≤ ⟪A u,u⟫) ∧
      LinearMap.ker A.toLinearMap = (rigidMap H.rows.bounded).range := by
  have := H.rows.finite
  obtain ⟨B,he⟩ := work_continuous H hs
  let R : StrongDual ℝ (Fields s) →L[ℝ] Fields s :=
    (toDual ℝ (Fields s)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A := R.comp B
  have eq (u v : Fields s) : ⟪A u,v⟫ = work18 w κ η u v := by
    change ⟪(toDual ℝ (Fields s)).symm (B u),v⟫ = _
    rw [toDual_symm_apply,he]
  refine ⟨A,?_,eq,?_,?_,?_⟩
  · intro u
    apply detected (Subset.rfl : s ⊆ s) (empty_subset s) H.rows.opened.measurableSet
      MeasurableSet.empty (Set.disjoint_empty _)
    intro v _
    obtain ⟨ht,hw⟩ := green_identity H hs.nonempty u v
    refine ⟨L2.integrable_inner (𝕜:=ℝ) (A u) v,ht,?_⟩
    rw [hw,← eq,L2.inner_def]
    rfl
  · intro u v
    rw [eq,real_inner_comm,eq,work_symm]
  · intro u
    rw [eq]
    exact work_nonneg H hs.nonempty u
  ext u
  rw [LinearMap.mem_ker,← rigid_iff H hs]
  change A u = 0 ↔ _
  constructor
  · intro h
    rw [← eq,h,inner_zero_left]
  intro h
  have hn : norm18 s w κ η u = 0 := by rw [← work_root H hs.nonempty,h,Real.sqrt_zero]
  apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
  rw [eq,work_symm]
  exact work_null H hs u hn _

#print axioms rigid_iff
#print axioms realized_operator

end NonLocalLib.Application.P4.Body
