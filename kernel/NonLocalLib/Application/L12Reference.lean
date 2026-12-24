module

public import NonLocalLib.Application.L12
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L12 · Construct the reference distribution from an observed contrast
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L12
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel NonLocalLib.Kernel.GaussianContrasts MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
variable {Ω E ι : Type*}
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {φ : ℝ → ℝ} {X : ι → Ω →L[ℝ] E}
  {B K : StrongDual ℝ E → StrongDual ℝ E → ℝ}
  [IsGaussian P] [DecidableEq ι] {i j k : ι}

/-- Exchangeability gives common directional means and one off-diagonal
covariance. The excess K can be arbitrary, including λI. -/
structure Moments (P : Measure Ω) (X : ι → Ω →L[ℝ] E)
    (B K : StrongDual ℝ E → StrongDual ℝ E → ℝ) : Prop where
  mean : ∀ i j (L : StrongDual ℝ E), (∫ x, L (X i x) ∂P) = ∫ x, L (X j x) ∂P
  cov : ∀ i j (L M : StrongDual ℝ E),
    cov[⇑(L.comp (X i)), ⇑(M.comp (X j)); P] =
      B L M + if i = j then K L M else 0

def contrast (X : ι → Ω →L[ℝ] E) (i j : ι) := Real.sqrt (1/2) • (X i - X j)

theorem obtain_reference (a : Moments P X B K) (hij : i ≠ j) :
    Profile P X (P.map (contrast X i j)) B := by
  have mem (F : StrongDual ℝ E) (m : ι) := IsGaussian.memLp_dual P (F.comp (X m)) 2 (by simp)
  have diff (F : StrongDual ℝ E) :
      ⇑F ∘ (contrast X i j) =
        fun x => Real.sqrt (1/2) * ((⇑(F.comp (X i)) - ⇑(F.comp (X j))) x) := by
    funext x
    simp [contrast]
  refine ⟨a.mean,?_⟩
  intro r s L M
  rw [a.cov]
  by_cases d : r=s
  · simp only [d,ite_true]
    congr 1
    rw [covariance_map L.continuous.aestronglyMeasurable M.continuous.aestronglyMeasurable
      (contrast X i j).continuous.aemeasurable, diff, diff, covariance_const_mul_left,covariance_const_mul_right,
      covariance_sub_sub (mem L i) (mem L j) (mem M i) (mem M j)]
    simp only [a.cov,ite_true,ite_eq_right hij,ite_eq_right hij.symm]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← mul_assoc,← sq,e]
    ring
  simp [d]

variable [CompleteSpace E] [SecondCountableTopology E]

theorem distances_finite {ν : Measure E} [IsGaussian ν] (a : Profile P X ν B)
    (hij : i ≠ j) (hf : Measurable φ)
    (hm : MemLp (fun ω => ‖X i ω - X j ω‖ * φ ‖X i ω - X j ω‖) 2 P) :
    MemLp (fun r => r * φ r) 2 (distances ν) := by
  have radial : Measurable (fun r => r * φ r) := measurable_id.mul hf
  have m : Measurable (fun x : E => ‖x‖ * φ ‖x‖) := radial.comp measurable_norm
  have h := (memLp_map_measure_iff (g:=fun x : E => ‖x‖ * φ ‖x‖)
    m.aestronglyMeasurable (X i - X j).continuous.aemeasurable).mpr hm
  rw [a.pair_law hij] at h
  have t := (memLp_map_measure_iff m.aestronglyMeasurable
    (pair E).continuous.aemeasurable).mp h
  have d : Measurable (fun p : E × E => ‖p.1 - p.2‖) := by fun_prop
  exact (memLp_map_measure_iff radial.aestronglyMeasurable d.aemeasurable).mpr t

-- claim: L12-t3-1@2
/-- The one-time coefficient, for a measurable interaction with finite
second moment on a single pair. For exchangeable Gaussians the common
mean and covariance conditions are needed only in real projections.
The auxiliary reference law is constructed from the observations. The
conditional improvement uses the mixed moment of the actual agents. -/
theorem at_one_time [Fintype ι] (a : Moments P X B K)
    (hN : 1 < Fintype.card ι) (hij : i ≠ j)
    (hf : Measurable φ)
    (hm : MemLp (fun ω => ‖X i ω - X j ω‖ * φ ‖X i ω - X j ω‖) 2 P) :
    let D := ∫ ω, ‖force φ (X i ω - X j ω)‖^2 ∂P
    (((Fintype.card ι : ℝ)-1) / (Fintype.card ι : ℝ)^2) * D ≤ energy P X φ ∧
    ∀ k, i ≠ k → j ≠ k → ∀ c : ℝ,
      c * D ≤ (∫ ω, ⟪force φ (X i ω - X j ω), force φ (X i ω - X k ω)⟫ ∂P) →
      coefficient (Fintype.card ι) c * D ≤ energy P X φ := by
  have := isGaussian_map (μ:=P) (contrast X i j)
  have ref := obtain_reference a hij
  have r := distances_finite ref hij hf hm
  have e := (row_entry ref hij hf r).2
  have sol := gaussian_coercivity ref hN hf r
  dsimp only
  rw [e]
  refine ⟨sol.1,fun k hik hjk c b => sol.2 c ?_⟩
  rwa [← cross_entry ref hij hik hjk hf r]

#print axioms at_one_time

end NonLocalLib.Application.L12
