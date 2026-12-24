module

public import NonLocalLib.Kernel.BondHistory
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# P7 · Irreversible bond damage

Du, Tao and Tian, J. Elasticity 132 (2018), pp. 199–205. All four
thresholds are distinct. The history supremum ranges over the whole
past interval, including the current time.
-/

@[expose] public section

open NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory MeasureTheory Set

noncomputable section

namespace NonLocalLib.Application.P7

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Past (T : ℝ) := ↥(Icc (-T) (0 : ℝ))

def now {T : ℝ} (hT : 0 ≤ T) : Past T := ⟨0, neg_nonpos.mpr hT, le_rfl⟩

-- claim: P7-result-2@1
/-- Proposition 1, (6), p. 201. For all four admissible thresholds the
exact piecewise force and damage laws are bounded and Lipschitz, with
explicit finite constants. The damage law is extended by one to stretches
below −1. No estimate at a zero-width transition is claimed. -/
theorem laws (s : Thresholds) :
    (∀ x, s.force x =
      if x ≤ s.a then 0 else
      if x < s.b then s.b * ((x - s.a) / (s.b - s.a)) else
      if x ≤ s.c then x else
      if x < s.d then s.c * ((s.d - x) / (s.d - s.c)) else 0) ∧
    (∀ x, s.damage x =
      if x < s.c then 1 else if x ≤ s.d then (s.d - x) / (s.d - s.c) else 0) ∧
    (∀ x, |s.force x| ≤ s.bound) ∧ (∀ x, 0 ≤ s.damage x ∧ s.damage x ≤ 1) ∧
    (∀ x y, |s.force x - s.force y| ≤ s.slope * |x - y|) ∧
    (∀ x y, |s.damage x - s.damage y| ≤ s.loss * |x - y|) :=
  ⟨s.force_eq, s.damage_eq, s.force_bound, s.damage_bounds, s.force_change, s.damage_change⟩

#print axioms laws

-- claim: P7-result-3@1
/-- Lemma 1, (10)–(11), pp. 203–205. Prove a uniform spatial bound on
the force difference and a linear growth bound from the inverse-length
moment (4). The peak uses the full stretch history. Collapsed bonds are
included. Uses pointwise uniformly bounded representatives and measurable
force densities. Constructing such representatives from continuous paths
in the L∞ quotient and proving quotient independence remain separate. -/
theorem historyEstimate {d : ℕ} {T M N δ A : ℝ} (s : Thresholds)
    (Ω : Set (Space d)) (k : Space d → Space d → ℝ) (hT : 0 ≤ T)
    (u v : Past T → Space d → Space d)
    (hw : ∀ x ∈ Ω, Integrable (weight k x) volume)
    (ha : ∀ x ∈ Ω, (∫ y, weight k x y) ≤ A)
    (hu : ∀ t z, ‖u t z‖ ≤ M) (hv : ∀ t z, ‖v t z‖ ≤ N)
    (hd : ∀ t z, ‖u t z - v t z‖ ≤ δ)
    (hmu : ∀ x ∈ Ω, AEStronglyMeasurable (density k s (now hT) u x) volume)
    (hmv : ∀ x ∈ Ω, AEStronglyMeasurable (density k s (now hT) v x) volume) :
    ∀ x ∈ Ω, Integrable (density k s (now hT) u x) volume ∧
      ‖internal volume k s (now hT) u x - internal volume k s (now hT) v x‖ ≤
        2 * A * sensitivity s * δ ∧
      ‖internal volume k s (now hT) u x‖ ≤ 2 * A * sensitivity s * M := by
  intro x hx
  exact ⟨density_integrable _ _ (hw x hx) hu (hmu x hx),
    internal_change _ _ (hw x hx) (ha x hx) hu hv hd (hmu x hx) (hmv x hx),
    internal_growth _ _ (hw x hx) (ha x hx) hu (hmu x hx)⟩

#print axioms historyEstimate

end NonLocalLib.Application.P7
