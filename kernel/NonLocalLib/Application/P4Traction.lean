module

public import NonLocalLib.Application.P4Displacement

/-!
# P4 · Prescribed tractions and uniqueness modulo rigid motions

For compatible loads the equation tested on balanced fields implies
the full weak equation. Its solution set is one rigid-motion orbit.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

variable {I : Set V} {b g : V → V}

theorem extend_tests (H : Coefficients s w κ η) (hs : IsConnected s)
    (d : FreeData s I b g) (hc : compatible s I b g) {u : Fields s}
    (sol : ∀ v ∈ balanced H.rows.bounded, work18 w κ η u v = freeLoad I b g v) :
    ∀ v, work18 w κ η u v = freeLoad I b g v := by
  intro v
  obtain ⟨a, hv⟩ := split_rigid H.rows.bounded v
  have h := sol _ hv
  change bilinear18 H hs.nonempty u (v - rigidMap H.rows.bounded a) =
    d.linear (v - rigidMap H.rows.bounded a) at h
  rw [map_sub, map_sub] at h
  change work18 w κ η u v - work18 w κ η u (rigidMap H.rows.bounded a) =
    freeLoad I b g v - freeLoad I b g (rigidMap H.rows.bounded a) at h
  rwa [rigid_work H hs, (compatible_iff _ d).mp hc a, sub_zero, sub_zero] at h

theorem add_rigid_work (H : Coefficients s w κ η) (hs : IsConnected s)
    (u v : Fields s) (a : Params) :
    work18 w κ η (u + rigidMap H.rows.bounded a) v = work18 w κ η u v := by
  rw [work_symm, ← bilinear_work H hs.nonempty, map_add, bilinear_work, bilinear_work,
    rigid_work H hs, add_zero, work_symm]

theorem free_estimate (H : Coefficients s w κ η) (hs : IsConnected s)
    {u : Fields s} {m : ℝ} (hm : 0 ≤ m)
    (test : work18 w κ η u u ≤ m * norm18 s w κ η u) :
    norm18 s w κ η u ≤ m := by
  rw [← work_root H hs.nonempty] at test ⊢
  rcases (Real.sqrt_nonneg (work18 w κ η u u)).eq_or_lt with h | h
  · rw [← h]
    exact hm
  apply le_of_mul_le_mul_right _ h
  rwa [← sq, Real.sq_sqrt (work_nonneg H hs.nonempty _)]

/-- A balanced solution is unique, its full orbit is characterized,
and all compatible data with a given dual bound have that energy bound. -/
def TractionProblem (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ)
    (hb : Bornology.IsBounded s) : Prop :=
  ∀ (I : Set V) (b g : V → V), FreeData s I b g → compatible s I b g →
  ∀ m : ℝ, 0 ≤ m →
    (∀ v : Fields s, gauged s v → |freeLoad I b g v| ≤ m * norm18 s w κ η v) →
    (∀ u : Fields s, gauged s u → ∀ v : Fields s, gauged s v → HasDerivAt
      (fun t : ℝ => potential18 w κ η (freeLoad I b g) 0 (u + t • v))
      (work18 w κ η u v - freeLoad I b g v) 0) ∧
    ∃ u : Fields s, gauged s u ∧ (∀ v, work18 w κ η u v = freeLoad I b g v) ∧
      (∀ y : Fields s, gauged s y →
        (∀ v, work18 w κ η y v = freeLoad I b g v) → y = u) ∧
      (∀ y : Fields s, (∀ v, work18 w κ η y v = freeLoad I b g v) ↔
        ∃ a, y = u + rigidMap hb a) ∧
      norm18 s w κ η u ≤ m ∧
      ∀ y : Fields s, gauged s y → y ≠ u →
        potential18 w κ η (freeLoad I b g) 0 u < potential18 w κ η (freeLoad I b g) 0 y

-- claim: P4-result-1@2
/-- Theorem 3, page 206. Solve (24) using (22), then recover all
solutions before quotienting. Balance is required only of the data,
and the bound on virtual work is needed only on the test section. -/
theorem prescribed_traction (H : Coefficients s w κ η) (hs : IsConnected s) :
    TractionProblem s w κ η H.rows.bounded := by
  intro I b g d hc m hm hF
  let W := balanced H.rows.bounded
  have : CompleteSpace W := balanced_complete _
  have h := affine_equilibrium H hs W (balanced_lower H hs) (freeLoad I b g) 0 hm
    (fun u _ v _ => map_add d.linear u v) (fun t v _ => map_smul d.linear t v)
    (fun v hv => hF v ((balanced_gauge _ v).mp hv))
  simp only [sub_zero] at h
  obtain ⟨diff, u, hu, sol, unique, _, minimum⟩ := h
  have all := extend_tests H hs d hc sol
  have bal := (balanced_gauge _ u).mp hu
  refine ⟨?_, u, bal, all, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    exact diff _ ((balanced_gauge _ _).mpr hx) _ ((balanced_gauge _ _).mpr hv)
  · intro y hy ey
    exact unique y ((balanced_gauge _ _).mpr hy) (fun v _ => ey v)
  · intro y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := split_rigid H.rows.bounded y
      let z := y - rigidMap H.rows.bounded a
      have hz : y = z + rigidMap H.rows.bounded a := (sub_add_cancel _ _).symm
      have ez (v : Fields s) : work18 w κ η z v = freeLoad I b g v := by
        rw [← add_rigid_work H hs z v a, ← hz, hy]
      exact ⟨a, hz.trans (congrArg (· + rigidMap H.rows.bounded a)
        (unique z ha (fun v _ => ez v)))⟩
    · rintro ⟨a, rfl⟩ v
      rw [add_rigid_work H hs, all]
  · exact free_estimate H hs hm ((all u).le.trans ((le_abs_self _).trans (hF u bal)))
  · exact fun y hy => minimum y ((balanced_gauge _ _).mpr hy)

#print axioms extend_tests
#print axioms free_estimate
#print axioms prescribed_traction

end NonLocalLib.Application.P4.Body
