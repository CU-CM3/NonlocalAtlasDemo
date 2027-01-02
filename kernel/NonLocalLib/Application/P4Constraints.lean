module

public import NonLocalLib.Application.P4Form
public import NonLocalLib.Kernel.FieldRestriction
import Mathlib.Tactic.Linarith

/-!
# P4 · Closed test spaces in (23) and (24)

The zero-volume condition and orthogonality to rigid motions give
different closed subspaces. Only the latter acts as a section of the
quotient on all fields.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

variable {I : Set V}

/-- Virtual displacements for the prescribed volume constraint. -/
def fixedSpace (hi : I ⊆ s) : Submodule ℝ (Fields s) :=
  Kernel.FieldRestriction.fixed V (show dom I ≤ dom s from Measure.restrict_mono_set _ hi)

theorem fixed_complete (hi : I ⊆ s) : CompleteSpace (fixedSpace hi) :=
  Kernel.FieldRestriction.complete_fixed _

theorem fixed_mem (hi : I ⊆ s) (u : Fields s) : u ∈ fixedSpace hi ↔ fixedOn I u :=
  Kernel.FieldRestriction.restrict_zero (show dom I ≤ dom s from Measure.restrict_mono_set _ hi) u

theorem same_data (hi : I ⊆ s) (u g : Fields s) :
    u - g ∈ fixedSpace hi ↔ (u : V → V) =ᵐ[dom I] (g : V → V) :=
  Kernel.FieldRestriction.prescribed (show dom I ≤ dom s from Measure.restrict_mono_set _ hi) u g

theorem fixed_lower (H : Coefficients s w κ η) (hs : IsConnected s)
    (hi : I ⊆ s) (ho : (interior I).Nonempty) :
    ∃ c > 0, ∀ u ∈ fixedSpace hi, c * ‖u‖ ≤ norm18 s w κ η u := by
  obtain ⟨c, hc, bound⟩ := (body_korn H hs).1 I hi ho
  refine ⟨c, hc, fun u hu => ?_⟩
  rw [← field_size u]
  exact bound _ ((fixed_mem hi u).mp hu) ((physical_iff H hs.nonempty _).mpr (Lp.memLp u))

/-- Canonical representatives for traction data. -/
def balanced (hb : Bornology.IsBounded s) : Submodule ℝ (Fields s) :=
  (rigidMap hb).rangeᗮ

theorem balanced_complete (hb : Bornology.IsBounded s) : CompleteSpace (balanced hb) :=
  IsClosed.completeSpace_coe (hs := (rigidMap hb).range.isClosed_orthogonal)

theorem params_sum (a : Params) : a = ∑ i : Gen, a i • Pi.single i (1 : ℝ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem rigid_span (hb : Bornology.IsBounded s) (a : Params) :
    rigidMap hb a = ∑ i : Gen, a i • rigidMap hb (Pi.single i 1) := by
  conv_lhs => rw [params_sum a]
  rw [map_sum]
  simp only [map_smul]

theorem balanced_inner (hb : Bornology.IsBounded s) (u : Fields s) :
    u ∈ balanced hb ↔ ∀ a : Params, ⟪u, rigidMap hb a⟫ = 0 := by
  rw [balanced, Submodule.mem_orthogonal']
  refine ⟨fun h a => h _ ⟨a, rfl⟩, ?_⟩
  rintro h _ ⟨a, rfl⟩
  exact h a

/-- The zero mean and zero infinitesimal rotation moments (22), in
components, give precisely the Hilbert space gauge. -/
theorem balanced_gauge (hb : Bornology.IsBounded s) (u : Fields s) :
    u ∈ balanced hb ↔ gauged s u := by
  have key (i : Gen) : ⟪u, rigidMap hb (Pi.single i 1)⟫ = ∫ x in s, ⟪u x, rigidTest i x⟫ := by
    have h := rigid_pair hb (Lp.memLp u) (Pi.single i 1)
    rw [Lp.toLp_coeFn, rigid_single] at h
    exact h
  rw [balanced_inner]
  refine ⟨fun h i => (key i).symm.trans (h _), ?_⟩
  intro h a
  rw [rigid_span, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right, key, h i, mul_zero]

/-- Every L² field is a balanced field plus a rigid motion. -/
theorem split_rigid (hb : Bornology.IsBounded s) (u : Fields s) :
    ∃ a : Params, u - rigidMap hb a ∈ balanced hb := by
  let K := (rigidMap hb).range
  have : FiniteDimensional ℝ K := Module.Finite.range _
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hk : K.starProjection u ∈ K := (K.orthogonalProjectionOnto u).property
  obtain ⟨a, ha⟩ := hk
  refine ⟨a, ?_⟩
  rw [ha]
  exact Submodule.sub_starProjection_mem_orthogonal u

/-- On the chosen section the quotient distance is the ordinary L² norm. -/
theorem balanced_norm (H : Coefficients s w κ η) (hs : IsConnected s)
    {u : Fields s} (hu : u ∈ balanced H.rows.bounded) :
    quotient18 s w κ η u = ‖u‖ := by
  obtain ⟨a, ha, min⟩ := best_rigid H.extend hs (Lp.memLp u)
  have h := min _ (rigid_in_kernel H.extend hs.nonempty 0)
  rw [L2_sub (Lp.memLp u) (rigid_mem H.rows.bounded a),
    L2_sub (Lp.memLp u) (rigid_mem H.rows.bounded 0), Lp.toLp_coeFn] at h
  change ‖u - rigidMap H.rows.bounded a‖ ≤ ‖u - rigidMap H.rows.bounded 0‖ at h
  rw [map_zero, sub_zero] at h
  rw [quotient18_eq H hs.nonempty, ha, L2_sub (Lp.memLp u) (rigid_mem H.rows.bounded a),
    Lp.toLp_coeFn]
  change ‖u - rigidMap H.rows.bounded a‖ = ‖u‖
  refine le_antisymm h ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  rw [norm_sub_sq_real, (balanced_inner _ _).mp hu a]
  linarith only [sq_nonneg ‖rigidMap H.rows.bounded a‖]

theorem balanced_lower (H : Coefficients s w κ η) (hs : IsConnected s) :
    ∃ c > 0, ∀ u ∈ balanced H.rows.bounded, c * ‖u‖ ≤ norm18 s w κ η u := by
  obtain ⟨c, hc, bound⟩ := (body_korn H hs).2
  refine ⟨c, hc, fun u hu => ?_⟩
  rw [← balanced_norm H hs hu]
  exact bound _ ((physical_iff H hs.nonempty _).mpr (Lp.memLp u))

theorem rigid_work (H : Coefficients s w κ η) (hs : IsConnected s)
    (u : Fields s) (a : Params) : work18 w κ η u (rigidMap H.rows.bounded a) = 0 := by
  let z := rigidMap H.rows.bounded a
  have ht := rigid_in_kernel H.extend hs.nonempty a
  have hq : quotient18 s w κ η z ≤ 0 := by
    rw [quotient18_eq H hs.nonempty]
    apply (quotient_le z ht).trans
    rw [L2_sub (Lp.memLp z) (rigid_mem H.rows.bounded a), Lp.toLp_coeFn]
    change ‖z - z‖ ≤ 0
    simp
  obtain ⟨C, hC, upper⟩ := body_upper H hs
  apply work_null H hs
  exact le_antisymm ((upper z (Lp.memLp z)).2.trans
    (mul_nonpos_of_nonneg_of_nonpos hC.le hq)) (Real.sqrt_nonneg _)

#print axioms fixed_lower
#print axioms balanced_gauge
#print axioms balanced_lower
#print axioms rigid_work

end NonLocalLib.Application.P4.Body
