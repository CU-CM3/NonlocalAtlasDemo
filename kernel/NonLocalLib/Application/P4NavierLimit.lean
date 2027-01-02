module

public import NonLocalLib.Application.P4NavierForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · Limit of the whole-space peridynamic Navier operator

Theorem 1, published p. 200. We use the splitting in the journal proof.
All pairings and limits are taken with a fixed, arbitrary orthonormal
basis. There is no conclusion here about solutions on bounded domains.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Navier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Longitudinal
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Application.P4.Body
open MeasureTheory FourierTransform TemperedDistribution Module
open scoped SchwartzMap LineDeriv

variable {W : ℝ → ℝ → ℝ} {κ η μ : ℝ}

def Identification (b : Basis) (κ η : ℝ) (w : ℝ → ℝ) (u : Field) : Prop :=
  (∀ x, P4.moment volume (radial w) x = phi w ∧
    Body.sigma univ (radial w) (fun _ => κ) (fun _ => η) x = pressure κ η w) ∧
  (∀ v, FiniteForm b η w u v) ∧
  (∀ A, Represents b κ η w u A ↔ A = operator b κ η w u) ∧
  (∀ ψ : Index → 𝓢(V, ℂ),
    (∑ i, represent (-1) (operator b κ η w u) i (conjugateTest (ψ i))) =
      -elasticForm b κ η w u (fun i => testData 1 (ψ i)))

theorem interpretation {w : ℝ → ℝ} {δ : ℝ} (h : Good δ w) (b : Basis) (κ η : ℝ) (u : Field) :
    Identification b κ η w u := by
  refine ⟨fun x => ⟨moment_identity w x,sigma_identity κ η w x⟩,
    finite_form h b η u,fun A => ?_,distribution_test h b κ η u⟩
  exact ⟨fun ha => pairing_unique fun v => (ha v).trans (physical_form h b κ η u v).symm,
    fun e => e.symm ▸ physical_form h b κ η u⟩

def Convergence (b : Basis) (κ η μ : ℝ) (W : ℝ → ℝ → ℝ)
    (U : ℝ → Field) (f : VectorDist) : Prop :=
  (∀ᶠ δ in 𝓝[>] (0:ℝ), Identification b κ η (W δ) (U δ)) ∧
  Strong (-1) (fun δ => represent (-1) (stretch b η (W δ) (U δ))) (bondLimit b μ f) ∧
  Strong (-1) (fun δ => represent (-1) (bulk b κ η (W δ) (U δ))) (pressureLimit b κ μ f) ∧
  Strong (-1) (fun δ => represent (-1) (operator b κ η (W δ) (U δ)))
    (classicalOperator b κ μ f)

-- claim: P4-result-2@2
/-- A moving input converging in the order-one coordinates is also
allowed. The three output limits are in the full order-minus-one norm. -/
theorem moving_limit_law (h : Horizons W η μ) (b : Basis) (κ : ℝ)
    {U : ℝ → Field} {u : Field} (hu : Tendsto U (𝓝[>] 0) (𝓝 u)) :
    Strong 1 (fun δ => represent 1 (U δ)) (represent 1 u) ∧
    Convergence b κ η μ W U (represent 1 u) := by
  obtain ⟨h₁,h₂,h₃⟩ := identify b κ μ u
  refine ⟨norm_limit 1 hu,h.good.mono fun _ hg => interpretation hg b κ η _,
    h₁ ▸ norm_limit (-1) (stretch_limit h b hu),
    h₂ ▸ norm_limit (-1) (bulk_limit h b κ hu),
    h₃ ▸ norm_limit (-1) (operator_limit h b κ hu)⟩

def poisson (κ μ : ℝ) := lame κ μ / (2 * (lame κ μ + μ))

-- claim: P4-result-2@2
/-- The instantaneous coefficient σ depends on the horizon when only
asymptotic normalization is imposed. The Lamé relation uses its limit.
For exact calibration the relation holds at every radius. -/
theorem navier_limit (h : Horizons W η μ) (b : Basis) (hk : 0 < κ)
    {f : VectorDist} (hf : ∀ i, MemSobolev 1 2 (f i)) :
    (3 * κ = 2 * μ + 3 * lame κ μ) ∧
    (0 < lame κ μ + μ) ∧
    (2 * (lame κ μ + μ) * poisson κ μ = lame κ μ) ∧
    (∀ w, shear η w = μ → pressure κ η w + μ = lame κ μ) ∧
    Tendsto (fun δ => pressure κ η (W δ) + μ) (𝓝[>] 0) (𝓝 (lame κ μ)) ∧
    ∃! u, represent 1 u = f ∧ Convergence b κ η μ W (fun _ => u) f ∧
      ∀ V : ℝ → Field, Tendsto V (𝓝[>] 0) (𝓝 u) →
        Strong 1 (fun δ => represent 1 (V δ)) f ∧ Convergence b κ η μ W V f := by
  have hp : 0 < lame κ μ + μ := by unfold lame; linarith [h.modulus]
  refine ⟨by unfold lame; ring,hp,?_,?_,?_,?_⟩
  · rw [poisson,mul_div_cancel₀ _ (by positivity)]
  · intro w hw
    rw [pressure_split,hw,sub_add_cancel]
  · simpa using (h.pressure_limit κ).add_const μ
  · obtain ⟨u,rfl,hu⟩ := coordinates hf
    exact ⟨u,⟨rfl,(moving_limit_law h b κ tendsto_const_nhds).2,
      fun _ he => moving_limit_law h b κ he⟩,fun v hv => hu v hv.1⟩

#print axioms moving_limit_law
#print axioms navier_limit

end NonLocalLib.Application.P4.Navier
