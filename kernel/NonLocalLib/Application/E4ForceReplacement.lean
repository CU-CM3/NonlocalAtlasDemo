module

public import NonLocalLib.Application.E4ForceDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The harmonic replacement in the zero-exterior variational class
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
structure Replacement (μ : Measure E) (p a : ℝ) (B : Set E) (w v : E → ℝ) : Prop where
  inside : Space μ p a v
  agree : ∀ᵐ x ∂μ, x ∉ B → v x = w x
  solves : E1Dirichlet.Solution μ B p a (kernel a) v

omit [Nontrivial E] in
theorem kernel_upper (μ : Measure E) [μ.IsAddHaarMeasure] (a : ℝ) :
    Upper μ a 1 (kernel a) := by
  refine ⟨zero_le_one,?_,fun _ _ => rad_nn _ _,?_⟩
  · unfold kernel radial;fun_prop
  filter_upwards with z
  rw [one_mul];exact le_rfl

omit [Nontrivial E] in
theorem action_integrable (hp : 1 < p) (hu : Space μ p a u) (hη : Space μ p a η) :
    Integrable (action p a u η) (μ.prod μ) :=
  test_int hp hu hη (kernel_upper μ a) hu.measurable (fun _ _ => rfl)

theorem normalized_kernel (μ : Measure E) [μ.IsAddHaarMeasure] (a : ℝ) :
    ∀ᵐ z ∂μ.prod μ, 1 ≤ kernel a z.1 z.2*‖z.1-z.2‖^a ∧
      kernel a z.1 z.2*‖z.1-z.2‖^a ≤ 1 := by
  have h : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : E × E => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall (fun x => (Measure.ae_ne μ x).mono (fun _ hy => Ne.symm hy))
  filter_upwards [h] with z hz
  have he := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [kernel,radial,rpow_neg he.le,inv_mul_cancel₀ (by positivity)]
  exact ⟨le_rfl,le_rfl⟩

theorem replace_on (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hw : Space μ p (dim E+s*p) w) (o : E) (r : ℝ) :
    ∃ v, Replacement μ p (dim E+s*p) (ball o r) w v := by
  have hK := kernel_upper μ (dim E+s*p)
  obtain ⟨⟨v,hv,hm,_⟩,hh⟩ := E1Dirichlet.dirichlet hs hp isOpen_ball isBounded_ball
    (Ω:=ball o r) hw one_pos le_rfl hK.meas hK.pos (normalized_kernel μ (dim E+s*p))
  exact ⟨v,hv.1,hv.2,(hh _ hv).mp hm⟩

end NonLocalLib.Application.E4.Force
