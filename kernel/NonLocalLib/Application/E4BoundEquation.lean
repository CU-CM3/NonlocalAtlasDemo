module

public import NonLocalLib.Application.E4BoundError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Dirichlet test space with nonintegrable exterior p-moment allowed
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

def kernel (a : ℝ) (x y : E) := radial a (x-y)

def action (p a : ℝ) (u η : E → ℝ) := test (kernel a) (gradient p u) η

def weightAt (p a : ℝ) (u : E → ℝ) (y : E) :=
  |u y|^(p-1) / (1+‖y‖^a)

def InTail (μ : Measure E) (p a : ℝ) (u : E → ℝ) : Prop :=
  LocallyIntegrable (fun y => |u y|^(p-1)) μ ∧ Integrable (weightAt p a u) μ

def ClassX (μ : Measure E) (Ω Ω' : Set E) (p a : ℝ) (w u : E → ℝ) :=
  Space (μ.restrict Ω') p a u ∧ InTail μ p a u ∧
    u =ᵐ[μ.restrict Ωᶜ] w

/-- In (2.7) both displayed integrals are finite. In the application a = N+sp.
The exterior value is unrestricted because the bound uses the tail of u itself. -/
structure Dirichlet (μ : Measure E) (Ω Ω' : Set E) (p a : ℝ) (f u : E → ℝ) : Prop where
  incl : Ω ⊆ Ω'
  meas : Measurable f
  localSpace : Space (μ.restrict Ω') p a u
  tail : InTail μ p a u
  weak : ∀ η, ClassX μ Ω Ω' p a 0 η →
    Integrable (action p a u η) (μ.prod μ) ∧
    (∫ z, action p a u η z ∂μ.prod μ) = ∫ x in Ω, f x * η x ∂μ

omit [BorelSpace E] in
theorem restrict_space (hu : Space (μ.restrict S) p a u) (h : T ⊆ S) :
    Space (μ.restrict T) p a u := by
  refine ⟨hu.measurable,hu.finite.mono_measure (Measure.restrict_mono h le_rfl),?_⟩
  have hi := hu.seminorm
  rw [Measure.prod_restrict] at hi ⊢
  exact hi.mono_measure (Measure.restrict_mono (Set.prod_mono h h) le_rfl)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem space_neg {ν : Measure E} (hu : Space ν p a u) :
    Space ν p a (fun x => -u x) := by
  refine ⟨hu.measurable.neg,?_,?_⟩
  · simpa only [abs_neg] using hu.finite
  apply hu.seminorm.congr
  filter_upwards with z
  simp only [density,neg_sub_neg,abs_sub_comm]

omit [BorelSpace E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Dirichlet.neg (hu : Dirichlet μ Ω Ω' p a f u) :
    Dirichlet μ Ω Ω' p a (fun x => -f x) (fun x => -u x) := by
  refine ⟨hu.incl,hu.meas.neg,space_neg hu.localSpace,?_,?_⟩
  · have he : weightAt p a (fun x => -u x) = weightAt p a u := by
      ext1 x
      simp [weightAt]
    simpa only [InTail,he,abs_neg] using hu.tail
  intro η hη
  obtain ⟨hi,he⟩ := hu.weak η hη
  have h : action p a (fun x => -u x) η = - action p a u η := by
    ext1 z
    simp only [Pi.neg_apply,action,test,gradient,flux,neg_sub_neg]
    ring
  rw [h,Pi.neg_def,integral_neg,he]
  refine ⟨hi.neg,?_⟩
  simp_rw [neg_mul,integral_neg]

end NonLocalLib.Application.E4.Bound
