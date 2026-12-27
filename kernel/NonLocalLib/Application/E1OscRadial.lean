module

public import NonLocalLib.Application.E1OscWhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Localizing Dirichlet data to arbitrary interior balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem radial_bounds (μ : Measure E) (a : ℝ) : Elliptic μ a 1 (kernel a) := by
  filter_upwards with z
  simp only [kernel,shell,one_mul,le_refl,and_self]

omit [Nontrivial E] in
theorem from_dirichlet (hp : 1 < p) (ha : 0 ≤ a)
    (hu : Dirichlet μ Ω Ω' p a 0 u) (hin : ball o R ⊆ Ω) :
    Solution μ (ball o R) p a 1 (kernel a) 0 u := by
  refine ⟨le_rfl,radial_bounds μ a,hu.meas,hu.localSpace.measurable,
    fun x r hi => restrict_space hu.localSpace (hi.trans (hin.trans hu.incl)),
    fun x r hr => far_integrable ha hr hu.localSpace.measurable hu.tail x,?_⟩
  intro η hη _ hi _
  have hz : ∀ x ∉ ball o R, η x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hi ht))
  obtain ⟨h₀,h₁⟩ := hu.weak η (compact_class hp hin hu.incl (localize hη Ω') hz)
  exact ⟨h₀,by simpa only [action,Pi.zero_apply,zero_mul,integral_zero] using h₁⟩

omit [Nontrivial E] in
theorem around_dirichlet (hp : 1 < p) (hs : 0 < σ)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) 0 u) (hΩ : IsOpen Ω) :
    Around μ Ω p σ 1 u := by
  intro x hx
  obtain ⟨R,hR,hi⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨R/2,half_pos hR,ball x R,kernel _,by rw [show 2*(R/2) = R by ring],
    from_dirichlet hp (add_nonneg (Nat.cast_nonneg _) hs.le) hu hi⟩

end NonLocalLib.Application.E1.Osc
