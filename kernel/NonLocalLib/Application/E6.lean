module

public import NonLocalLib.Kernel.ImplicitEnergy
import Mathlib.Tactic.Positivity

/-!
# E6 · Positive-part contraction for weighted extensions

De Pablo, Quirós, Rodríguez and Vázquez, Theorems 7.1–7.3,
PDF pp. 19–21. For the cylinder take ρ = μσ y^(1−σ), multiplied
by the time step for an implicit evolution. The two measure spaces
keep the trace and extension integrals distinct.
-/

public section
namespace NonLocalLib.Application.E6
open MeasureTheory NonLocalLib.Kernel ImplicitFlow OrderGap Real

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u v f g : X → ℝ} {ρ U G : Y → ℝ} {m : ℝ}

-- claim: E6-t7-1@1
/-- The one-sided resolvent bound on a weighted cylinder and the
trace supremum bound from two constant barriers. The comparison
tests with those barriers are explicit assumptions. The existence
of a minimizing extension is not asserted. -/
theorem cylinder (hm : 0 < m) (s : Step μ ν m u v f g ρ U G)
    {B : ℝ} (bound : ∀ᵐ x ∂μ, |f x| ≤ B)
    (upper : ∃ V H, Step μ ν m u (fun _ => B) f (fun _ => B) ρ V H)
    (lower : ∃ V H, Step μ ν m (fun _ => -B) u (fun _ => -B) f ρ V H) :
    gap μ u v ≤ gap μ f g ∧ ∀ᵐ x ∂μ, |pressure m (u x)| ≤ B^m := by
  obtain ⟨_,_,a⟩ := upper
  obtain ⟨_,_,b⟩ := lower
  have hi := comparison hm a (bound.mono fun _ hx => (abs_le.mp hx).2)
  have lo := comparison hm b (bound.mono fun _ hx => (abs_le.mp hx).1)
  refine ⟨resolvent hm s,?_⟩
  filter_upwards [hi,lo] with x hx hy
  rw [magnitude hm]
  exact rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨hy,hx⟩) hm.le

#print axioms cylinder

-- claim: E6-t7-2@1
/-- Derive (7.6) in the strong L¹ limit and the weighted discrete
energy estimate on p. 20 for any number of steps. The grid tests
and L¹ convergence are inputs. Weak compactness and passage of the
energy estimate to the limit remain separate. -/
theorem cylinderFlow {P Q : ℕ → ℕ → X → ℝ} {N : ℕ → ℕ}
    {a H : ℕ → ℕ → Y → ℝ} (hm : 0 < m) (h : Approximation μ ν m u v f g P Q N)
    (tests : ∀ n k, k < N n →
      TestedEnergy μ ν m (P n (k+1)) (P n k) (a n k) (H n k)) :
    gap μ u v ≤ gap μ f g ∧ ∀ n, (∑ k ∈ Finset.range (N n), bulk ν (a n k) (H n k)) +
      storage μ m (P n (N n)) ≤ storage μ m (P n 0) :=
  ⟨(ImplicitFlow.limit hm h).1,fun n => accumulated hm (tests n)⟩

#print axioms cylinderFlow

-- claim: E6-t7-3@1
/-- Derive (7.7) by two limits. First pass to the implicit time limit
at each truncation, then to the full domain using zero extensions in
L¹ for the data and final values. The extension-domain measures can
vary with the truncation. Existence of both limits is assumed. -/
theorem exhaust {P Q : ℕ → ℕ → ℕ → X → ℝ} {N : ℕ → ℕ → ℕ}
    {U V F G : ℕ → X → ℝ} (hm : 0 < m) (cylinderMeasure : ℕ → Measure Y)
    (h : ∀ n, Approximation μ (cylinderMeasure n) m (U n) (V n) (F n) (G n)
      (P n) (Q n) (N n))
    (l : Approximates μ U u) (r : Approximates μ V v)
    (a : Approximates μ F f) (b : Approximates μ G g) :
    gap μ u v ≤ gap μ f g ∧ (f ≤ᵐ[μ] g → u ≤ᵐ[μ] v) := by
  have c := pass l r a b fun n => (ImplicitFlow.limit hm (h n)).1
  exact ⟨c,OrderGap.compare l.finite r.finite a.finite b.finite c⟩

#print axioms exhaust

end NonLocalLib.Application.E6
