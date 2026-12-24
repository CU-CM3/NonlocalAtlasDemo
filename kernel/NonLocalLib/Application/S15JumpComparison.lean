module

public import NonLocalLib.Application.S15JumpGibbs
public import NonLocalLib.Application.S15JumpProjection
public import NonLocalLib.Application.S15JumpRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · A precise analogue of the jump comparison

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

This analysis concerns a specified cutoff. The plotted numerical
settings remain separate. Use the first N odd sine
frequencies, real variables t = x − π, and the periodic sign with
zero values at the jumps. The kernel equals 3/δ³ on the horizon.
The factor κ = 2 corresponds to (1.2), while κ = 1 corresponds to
the mass convention of Section 4.1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

variable {κ : ℝ}

def mass (δ κ : ℝ) := κ * (6 / δ^2)

def boxDiffusion (δ κ : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  κ * ∫ z in Icc (-δ) δ, (3 / δ^3) * (u t - u (t+z))

lemma mass_positive (hδ : 0 < δ) (hκ : 0 < κ) : 0 < mass δ κ := by
  unfold mass
  positivity

lemma box_formula (hδ : 0 < δ) (κ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hi : IntegrableOn (fun z => u (t+z)) (Icc (-δ) δ) volume) :
    boxDiffusion δ κ u t = diffusion δ (mass δ κ) u t := by
  rw [boxDiffusion,integral_const_mul,integral_sub (integrable_const _) hi,
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith),
    diffusion,average,mass]
  field_simp
  ring

def PeriodicSolution (δ κ : ℝ) (u : ℝ → ℝ) : Prop :=
  Function.Periodic u (2*π) ∧ (∀ a b, IntervalIntegrable u volume a b) ∧
    (∫ t in Icc (-π) π, u t) = 0 ∧ ∀ t, boxDiffusion δ κ u t = forcing t

lemma solution_iff (hδ : 0 < δ) (κ : ℝ) (u : ℝ → ℝ) :
    PeriodicSolution δ κ u ↔ Solves δ (mass δ κ) u := by
  constructor
  · rintro ⟨hp,hi,hz,he⟩
    refine ⟨hp,hi,hz,?_⟩
    intro t
    have ht : IntegrableOn (fun z => u (t+z)) (Icc (-δ) δ) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hδ.le)]
      simpa only [add_sub_cancel_right] using (hi (-δ+t) (δ+t)).comp_add_left t
    rw [← box_formula hδ κ u t ht]
    exact he t
  · intro h
    exact ⟨h.periodic,h.integrable,h.centered,fun t =>
      (box_formula hδ κ u t (h.shift hδ t)).trans (h.equation t)⟩

lemma box_unique (hδ : 0 < δ) (hκ : 0 < κ) (u : ℝ → ℝ) :
    PeriodicSolution δ κ u ↔ u = solution δ (mass δ κ) := by
  have hc := mass_positive hδ hκ
  rw [solution_iff hδ]
  exact ⟨fun h => Solves.unique hδ hc h (solves hδ hc),fun h => h.symm ▸ solves hδ hc⟩

lemma projected_systems (hδ : 0 < δ) (hκ : 0 < κ) (N : ℕ) :
    let C := mass δ κ
    direct δ C N = oddProjection N (solution δ C) ∧
    regularSum δ C N = oddProjection N (correction δ C) ∧
    (∀ t, boxDiffusion δ κ (direct δ C N) t = oddProjection N forcing t) ∧
    (∀ t, boxDiffusion δ κ (regularSum δ C N) t =
      oddProjection N (average δ forcing) t) := by
  have hc := mass_positive hδ hκ
  obtain ⟨hf,hu,ha,hr⟩ := projections hδ hc N
  refine ⟨hu,hr,?_,?_⟩
  · intro t
    have hi : IntegrableOn (fun z => direct δ (mass δ κ) N (t+z))
        (Icc (-δ) δ) volume :=
      ((direct_continuous δ (mass δ κ) N).comp
        (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    exact (box_formula hδ κ _ t hi).trans
      ((direct_equation hδ hc N t).trans (congrFun hf t))
  · intro t
    have hs : Continuous (regularSum δ (mass δ κ) N) :=
      continuous_finsetSum _ (fun j _ => regularMode_continuous _ _ j)
    have hi : IntegrableOn (fun z => regularSum δ (mass δ κ) N (t+z))
        (Icc (-δ) δ) volume :=
      (hs.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    exact (box_formula hδ κ _ t hi).trans
      ((regularSum_equation hδ hc N t).trans (congrFun ha t))

-- claim: S15-result-7@1
/-- Analytical counterpart of the sign-source experiment under the
specified odd-frequency cutoff. The exact solution has one-sided
limits ±1/C. Direct Fourier sums converge pointwise and have persistent
overshoot on both sides. Subtracting the explicit sign term before the
Fourier solve gives uniform convergence with a finite-cutoff bound. -/
theorem jumpComparison (hδ : 0 < δ) (hκ : 0 < κ) :
    let C := mass δ κ
    (∀ u, PeriodicSolution δ κ u ↔ u = solution δ C) ∧
    Tendsto (solution δ C) (𝓝[>] 0) (𝓝 (1/C)) ∧
    Tendsto (solution δ C) (𝓝[<] 0) (𝓝 (-(1/C))) ∧
    Continuous (correction δ C) ∧ Continuous (average δ forcing) ∧
    (∀ N,
      direct δ C N = oddProjection N (solution δ C) ∧
      regularSum δ C N = oddProjection N (correction δ C) ∧
      (∀ t, boxDiffusion δ κ (direct δ C N) t = oddProjection N forcing t) ∧
      (∀ t, boxDiffusion δ κ (regularSum δ C N) t =
        oddProjection N (average δ forcing) t)) ∧
    (∀ t, Tendsto (fun N => direct δ C N t) atTop (𝓝 (solution δ C t))) ∧
    Tendsto probe atTop (𝓝 0) ∧
    (∀ᶠ N in atTop,
      1/C + 1/(90*C) < direct δ C N (probe N) ∧
      direct δ C N (-probe N) < -(1/C) - 1/(90*C) ∧
      solution δ C (probe N) + 1/(90*C) < direct δ C N (probe N) ∧
      direct δ C N (-probe N) < solution δ C (-probe N) - 1/(90*C)) ∧
    (¬ TendstoUniformly (direct δ C) (solution δ C) atTop) ∧
    TendstoUniformly (splitApprox δ C) (solution δ C) atTop ∧
    (∀ N : ℕ, 0 < N → 2 ≤ freq N * δ → ∀ t,
      |solution δ C t - splitApprox δ C N t| ≤ rateConstant δ C / N) := by
  have hC := mass_positive hδ hκ
  exact ⟨box_unique hδ hκ, solution_right hδ hC, solution_left hδ hC,
    continuous_correction hδ hC, average_continuous hδ, projected_systems hδ hκ,
    direct_limit hδ hC, probe_limit, gibbs hδ hC, direct_not_uniform hδ hC,
    split_uniform hδ hC, fun _ hN ht => split_error hδ hC hN ht⟩

#print axioms box_unique
#print axioms projected_systems
#print axioms jumpComparison

end NonLocalLib.Application.S15.FourierJump
