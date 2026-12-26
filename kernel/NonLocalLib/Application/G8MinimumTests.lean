module

public import NonLocalLib.Application.G8MinimumRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation up to the boundary and away from finitely many labels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

/-- Sum of the errors in the value and the weighted derivative. -/
def jetError (γ u : E → ℝ) (G : E → E →L[ℝ] ℝ) (f : E → ℝ) (x : E) :=
  (u x-f x)^2 + γ x * ‖G x - fderiv ℝ f x‖^2

/-- Ordinary smooth graph realization of H¹, in the unweighted norm. -/
def smoothH (μ : Measure E) (Ω : Set E) (u : E → ℝ) (G : E → E →L[ℝ] ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    (∫ x in Ω, jetError (fun _ => 1) u G f x ∂μ) < ε

/-- Closure in the norm of (24)–(25). On a bounded domain the
support in the closed domain is compact. It need only avoid the
labels, not the exterior boundary. -/
def labelClosure (μ : Measure E) (Ω : Set E) (γ : E → ℝ) (p : ι → E)
    (u : E → ℝ) (G : E → E →L[ℝ] ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    (∀ i, ∀ᶠ x in 𝓝 (p i), f x = 0) ∧
    IntegrableOn (jetError γ u G f) Ω μ ∧
    (∫ x in Ω, jetError γ u G f x ∂μ) < ε

variable [μ.IsAddHaarMeasure]

theorem compact_l2 (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {V : Type*} [NormedAddCommGroup V] {v : E → V} (hv : Continuous v) :
    MemLp v 2 (μ.restrict Ω) := by
  let : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hv.continuousOn
  exact MemLp.of_bound hv.aestronglyMeasurable C
    (ae_restrict_of_forall_mem ho.measurableSet fun x hx => hC x (subset_closure hx))

theorem control_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemLp f 2 (μ.restrict Ω) ∧ MemLp (fderiv ℝ f) 2 (μ.restrict Ω) := by
  exact ⟨compact_l2 ho hb hf.continuous,compact_l2 ho hb (hf.continuous_fderiv (by simp))⟩

theorem ordinary_error (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (H : H1 μ Ω u G) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (jetError (fun _ => 1) u G f) Ω μ := by
  obtain ⟨hv,hg⟩ := control_smooth (μ := μ) ho hb hf
  unfold jetError
  simp only [one_mul]
  exact
    ((H.value.sub hv).integrable_sq.add (H.grad.sub hg).norm.integrable_sq)

end NonLocalLib.Application.G8.Balls.Variational
