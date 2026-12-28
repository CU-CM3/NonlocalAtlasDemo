module

public import NonLocalLib.Application.G6NormalizedOperator
public import NonLocalLib.Kernel.GraphSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Conditional spectral conclusions for both graph Laplacians -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G6.SamplingLimit
open MeasureTheory Filter Topology Module NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator

open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure]
    {μ : Measure E} {η : ℝ → ℝ} {ρ : E → ℝ} {M r : ℝ}

variable [IsProbabilityMeasure μ] {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ}

variable {S : Sampling μ ν ε} {G : (E → ℝ) → ℝ≥0∞}
variable {σ : ℝ}

-- claim: G6-t1-2@1
/-- Theorem 1.2 (1)–(3), pp. 8 and 27–32. On a matching outcome
with distinct labels, start at continuum Γ convergence and compactness.
At each continuum min-max level this gives the eigenvalue limit, compact
eigenvectors with the limiting mode property, and convergence of entire
multiplicity blocks. Identification of the continuum levels and
eigenspaces and the probabilistic matching input remain external. -/
theorem original_spectrum (h : Profile η) (d : ℕ) (C : Cloud S) (hs : 0 < σ)
    (H : LocalLimit μ η d 2 (fun u => ENNReal.ofReal σ * G u))
    (J : LocalCompact μ η d 2) : SpectralLimit (original_pair h d C) G σ := by
  obtain ⟨L,K⟩ := dirichlet h S H J
  exact (original_pair h d C).scaled L K hs (fun _ => rfl)

theorem mass_pos (h : Profile η) (D : Density m μ ρ M)
    (hi : Integrable (fun z => η ‖z‖) m) (V : SmallBalls μ (finrank ℝ E))
    (S : Sampling μ ν ε) : 0 < mass η m := by
  obtain ⟨b,_,hb,hb',_⟩ := (D.transported h hi V S).inRange
  obtain ⟨x,hx⟩ := hb'.exists
  exact pos_of_mul_pos_left (hb.trans_le hx.1) (D.nonneg _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [m.IsAddHaarMeasure] in
theorem split_mass (hs : 0 < σ)
    (hq : ∀ (a : ℝ), 0 < a → ∀ u, G (a • u) = ENNReal.ofReal (a^2) * G u)
    (hp : 0 < mass η m) (ρ u : E → ℝ) :
    ENNReal.ofReal σ * G (down (fun x => mass η m * ρ x) u) =
      ENNReal.ofReal (σ / mass η m) * G (down ρ u) := by
  have h₁ : down (fun x => mass η m * ρ x) u = (Real.sqrt (mass η m))⁻¹ • down ρ u := by
    funext x
    simp only [down,Pi.smul_apply,smul_eq_mul,Real.sqrt_mul hp.le,mul_inv,mul_assoc]
  rw [h₁,hq _ (by positivity),inv_pow,Real.sq_sqrt hp.le,← mul_assoc,
    ← ENNReal.ofReal_mul hs.le,div_eq_mul_inv]

-- claim: G6-t1-5@1
/-- Theorem 1.5 (1)–(3), pp. 10 and 33–36. Transport a quadratic
continuum input through the empirical degree change. The scaled limit
has factor σ/β and the energy of u/√ρ. No simple eigenvalue or
convergent choice of basis is assumed. This is deterministic, given
the continuum inputs, the indicated level spaces and the matchings.
The subsequent clustering assertion is separate. -/
theorem normalized_spectrum (h : Profile η) (D : Density m μ ρ M)
    (hi : Integrable (fun z => η ‖z‖) m) (V : SmallBalls μ (finrank ℝ E))
    (C : Cloud S) (hs : 0 < σ)
    (hq : ∀ (a : ℝ), 0 < a → ∀ u, G (a • u) = ENNReal.ofReal (a^2) * G u)
    (H : LocalLimit μ η (finrank ℝ E) 2 (fun u => ENNReal.ofReal σ * G u))
    (J : LocalCompact μ η (finrank ℝ E) 2) :
    SpectralLimit (norm_pair h C) (fun u => G (down ρ u)) (σ / mass η m) := by
  obtain ⟨L,K⟩ := normalized_limit h D hi V S H J
  have hp := mass_pos h D hi V S
  exact (norm_pair h C).scaled L K (div_pos hs hp) (split_mass hs hq hp ρ)

#print axioms original_spectrum
#print axioms mass_pos
#print axioms split_mass
#print axioms normalized_spectrum
end NonLocalLib.Application.G6.SamplingLimit
