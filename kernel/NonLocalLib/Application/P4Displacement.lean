module

public import NonLocalLib.Application.P4Affine
public import NonLocalLib.Application.P4Loads

/-!
# P4 · Prescribed displacements

The trial set consists of all extensions of the volume datum. We
quantify over its lifts g, so that no choice of a minimizer of the
extension energy is needed. The load is tested only on fixed fields.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

variable {I : Set V}

/-- The trace seminorm on page 204. Its value depends only on the
prescribed data on I. -/
def volumeTrace (w : V → V → ℝ) (κ η : V → ℝ) (I : Set V) (g : Fields s) :=
  sInf {r | ∃ d : Fields s, (d : V → V) =ᵐ[dom I] (g : V → V) ∧ r = norm18 s w κ η d}

theorem trace_independent (w : V → V → ℝ) (κ η : V → ℝ) {u v : Fields s}
    (h : (u : V → V) =ᵐ[dom I] (v : V → V)) :
    volumeTrace w κ η I u = volumeTrace w κ η I v := by
  have e (d : Fields s) : (d : V → V) =ᵐ[dom I] (u : V → V) ↔
      (d : V → V) =ᵐ[dom I] (v : V → V) :=
    ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  simp only [volumeTrace, e]

/-- Virtual work and stability for every lift of the prescribed trace.
The number m can be any valid dual bound on the test space. -/
def PrescribedProblem (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) : Prop :=
  ∀ I : Set V, I ⊆ s → (interior I).Nonempty →
  ∀ (b : V → V) (m : ℝ), 0 ≤ m →
    (∀ v : Fields s, fixedOn I v → testable (s \ I) b v) →
    (∀ v : Fields s, fixedOn I v → |loadOn (s \ I) b v| ≤ m * norm18 s w κ η v) →
  ∀ g : Fields s,
    (∀ u : Fields s, (u : V → V) =ᵐ[dom I] (g : V → V) →
      ∀ v : Fields s, fixedOn I v → HasDerivAt
        (fun t : ℝ => potential18 w κ η (loadOn (s \ I) b) g (u + t • v))
        (work18 w κ η u v - loadOn (s \ I) b v) 0) ∧
    ∃ u : Fields s, (u : V → V) =ᵐ[dom I] (g : V → V) ∧
      (∀ v : Fields s, fixedOn I v → work18 w κ η u v = loadOn (s \ I) b v) ∧
      (∀ y : Fields s, (y : V → V) =ᵐ[dom I] (g : V → V) →
        (∀ v : Fields s, fixedOn I v → work18 w κ η y v = loadOn (s \ I) b v) → y = u) ∧
      norm18 s w κ η u ≤ m + volumeTrace w κ η I g ∧
      ∀ y : Fields s, (y : V → V) =ᵐ[dom I] (g : V → V) → y ≠ u →
        potential18 w κ η (loadOn (s \ I) b) g u <
          potential18 w κ η (loadOn (s \ I) b) g y

-- claim: P4-result-1@2
/-- Theorem 2, page 206. For (23) the unknown is the full field with
its given trace. Only the correction belongs to the fixed space.
The nonempty-interior hypothesis is explicit as in Proposition 1. -/
theorem prescribed_displacement (H : Coefficients s w κ η) (hs : IsConnected s) :
    PrescribedProblem s w κ η := by
  intro I hi ho b m hm ht hF g
  let W := fixedSpace hi
  have : CompleteSpace W := fixed_complete hi
  have test (v : Fields s) (hv : v ∈ W) := ht v ((fixed_mem hi v).mp hv)
  have f := affine_equilibrium H hs W (fixed_lower H hs hi ho) (loadOn (s \ I) b) g hm
    (fun u hu v hv => load_add sdiff_subset b (test u hu) (test v hv))
    (fun t v _ => load_scale sdiff_subset b t v)
    (fun v hv => hF v ((fixed_mem hi v).mp hv))
  simpa only [W, same_data hi, fixed_mem hi, volumeTrace] using f

#print axioms trace_independent
#print axioms prescribed_displacement

end NonLocalLib.Application.P4.Body
