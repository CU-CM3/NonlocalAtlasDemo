module

public import NonLocalLib.Application.E7TailWindow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Uniform rates and radial exponents
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

def sizeCap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (a A : ℝ) :=
  A * (∫ x : E, exp (-a*‖x‖)) + 1

omit [Nontrivial E] in
theorem sizeCap_nn (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (hA : 0 < A) (a : ℝ) :
    0 ≤ sizeCap E a A := add_nonneg (mul_nonneg hA.le
      (integral_nonneg fun _ => (exp_pos _).le)) zero_le_one

omit [Nontrivial E] in
theorem gap_integrals (hu : Integrable u) (hf : Integrable f) (S : Set E) :
    |(∫ x in S, f x) - ∫ x in S, u x| ≤ gap0 f u := by
  rw [← integral_sub hf.integrableOn hu.integrableOn]
  apply (abs_integral_le_integral_abs).trans
  exact setIntegral_le_integral (hf.sub hu).abs (Eventually.of_forall fun _ => abs_nonneg _)

theorem mass_from_trace (hu : Integrable u) (hf : Integrable f)
    (h₀ : ∀ᵐ z ∂volume, u z ≤ A*exp (-a*‖z‖)) (ha : 0 < a) (hg : gap0 f u ≤ 1) :
    (∫ x, f x) ≤ sizeCap E a A := by
  have hm := integral_mono_ae hu ((exponential_int E ha).const_mul A) h₀
  rw [integral_const_mul] at hm
  have hh := gap_integrals hu hf univ
  rw [setIntegral_univ,setIntegral_univ] at hh
  unfold sizeCap
  linarith only [hg,(le_abs_self _).trans hh,hm]

omit [Nontrivial E] in
theorem continuity_of_windows (hU : ∀ t ≥ 0, Integrable (U t))
    (hc : ∀ t > 0, Tendsto (fun r => gap0 (U r) (U t)) (𝓝 t) (𝓝 0)) (S : Set E) :
    ContinuousOn (fun t => ∫ x in S, U t x) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hc t ht)
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [Real.dist_eq]
  exact gap_integrals (hU t ht.le) (hU r hr.le) S

#print axioms sizeCap_nn
#print axioms gap_integrals
#print axioms mass_from_trace
#print axioms continuity_of_windows

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

def Travel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s D L a A C : ℝ) :=
  Rate E s (transportFactor E s D) (divergenceFactor E s D) a L (sizeCap E a A) C

theorem travel_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : subcritical E s) (hD : 0 < D) (ha : 0 < a) (L A : ℝ) :
    ∃ C > (0:ℝ), Travel E s D L a A C := by
  obtain ⟨hc,hk⟩ := factors_positive hs hD
  obtain ⟨C,hC⟩ := rates E s L (sizeCap E a A) hc hk ha
  exact ⟨C,hC.pos,hC⟩

#print axioms travel_exists

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem least_direction (ha : 0 < a) (x : E) :
    ∃ e : E, ‖e‖ ≤ a ∧ ⟪e,x⟫ = -a*‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0,by simpa using ha.le,by simp [h]⟩
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr h
  refine ⟨(-a/‖x‖) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos ha,abs_of_pos hx,
      div_mul_cancel₀ _ hx.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp

#print axioms least_direction

end NonLocalLib.Application.E7Fifth.Viscous
