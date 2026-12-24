module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# I4 · Exterior reconstruction and the normalized blow-up

Related arguments in arXiv:1801.04449v1 (2018), Sections 4 and 5.
These models do not authenticate the 2020 accepted manuscript.
The sign convention below is L u + q u = 0.
-/

@[expose] public section

open Filter Topology MeasureTheory

noncomputable section

namespace NonLocalLib.Application.I4Blowup

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Subtract the known exterior input before applying the interior inverse.
Division is used only where the reconstructed field does not vanish. -/
def readPotential (A : (X → ℝ) →ₗ[ℝ] Y) (L : (X → ℝ) → X → ℝ)
    (recover : Y → X → ℝ) (f : X → ℝ) (y : Y) (x : X) :=
  let u := f + recover (y - A f)
  (-L u x) / u x

-- claim: I4-t1@1
/-- One-input model for bounded potentials. Assume an inverse for the
exterior measurement A on fields with zero exterior data, and the
nonvanishing conclusion of measurable continuation for this input.
Recover the potential almost everywhere from A u, f, and the interior
operator L. The construction of the exterior inverse is separate. -/
theorem bounded [MeasurableSpace X] (μ : Measure X) (A : (X → ℝ) →ₗ[ℝ] Y)
    (L : (X → ℝ) → X → ℝ) (recover : Y → X → ℝ)
    (V : Submodule ℝ (X → ℝ)) (inv : ∀ v ∈ V, recover (A v) = v)
    (u f q : X → ℝ) (data : u - f ∈ V)
    (eq : ∀ᵐ x ∂μ, L u x + q x * u x = 0)
    (nonzero : ∀ᵐ x ∂μ, u x ≠ 0) :
    readPotential A L recover f (A u) =ᵐ[μ] q := by
  filter_upwards [eq, nonzero] with x hx hn
  unfold readPotential
  rw [← map_sub, inv _ data, add_sub_cancel]
  exact (div_eq_iff hn).mpr (by linarith)

#print axioms bounded

-- claim: I4-t1@1
/-- Continuous-potential model. For each of two solutions with matching
data, assume exact recovery of the zero-exterior part. A common dense
set where the equation holds and the field is nonzero suffices for
pointwise uniqueness. No pointwise validity at a zero is assumed. -/
theorem continuous [TopologicalSpace X] (A : (X → ℝ) →ₗ[ℝ] Y)
    (L : (X → ℝ) → X → ℝ) (recover : Y → X → ℝ)
    (V : Submodule ℝ (X → ℝ)) (inv : ∀ v ∈ V, recover (A v) = v)
    (u w f q p : X → ℝ) (hu : u - f ∈ V) (hw : w - f ∈ V)
    (data : A u = A w) (hq : Continuous q) (hp : Continuous p)
    (good : Dense {x | L u x + q x * u x = 0 ∧ L w x + p x * w x = 0 ∧ u x ≠ 0}) :
    q = p := by
  have same : u = w := by
    have heq : u - f = w - f := by
      rw [← inv _ hu, ← inv _ hw, map_sub, map_sub, data]
    exact sub_left_inj.mp heq
  subst w
  have h : Set.EqOn q p {x | L u x + q x * u x = 0 ∧ L u x + p x * u x = 0 ∧ u x ≠ 0} := by
    intro x hx
    exact mul_right_cancel₀ hx.2.2 (by linarith [hx.1, hx.2.1])
  exact funext (fun x => h.closure hq hp (good x))

#print axioms continuous

-- claim: I4-t3@1
/-- Blow-up model for measurable continuation. A nonzero solution would
give normalized bulk fields and traces controlled by a positive power
of the exceptional volume fraction. Assume a strong bulk/trace limit
with convergence of the weak test pairings on a common subsequence,
the scaled Robin bound, and uniqueness for the limiting zero Cauchy
data. Deduce a contradiction. The density, compactness, trace Sobolev
and boundary continuation results themselves are hypotheses. -/
theorem normalized {H T Z Φ : Type*} [NormedAddCommGroup H] [NormedAddCommGroup T]
    (U : Z → H) (tr : Z → T) (test : Z → Φ → ℝ)
    (v : ℕ → Z) (w : Z) (θ σ : ℕ → ℝ) (a M : ℝ) (C : Φ → ℝ)
    (ha : 0 < a) (density : Tendsto θ atTop (𝓝 0))
    (scale : Tendsto σ atTop (𝓝 0))
    (norm : ∀ n, ‖U (v n)‖ = 1)
    (small : ∀ n, ‖tr (v n)‖ ≤ M * θ n ^ a)
    (robin : ∀ n φ, |test (v n) φ| ≤ σ n * C φ * ‖tr (v n)‖)
    (hU : Tendsto (fun n => U (v n)) atTop (𝓝 (U w)))
    (htr : Tendsto (fun n => tr (v n)) atTop (𝓝 (tr w)))
    (htest : ∀ φ, Tendsto (fun n => test (v n) φ) atTop (𝓝 (test w φ)))
    (unique : tr w = 0 → (∀ φ, test w φ = 0) → U w = 0) : False := by
  have ht : tr w = 0 := by
    have hpow := (density.rpow_const (Or.inr ha.le)).const_mul M
    have h := le_of_tendsto_of_tendsto' htr.norm hpow small
    simpa [Real.zero_rpow ha.ne'] using h
  have hf : ∀ φ, test w φ = 0 := by
    intro φ
    have h := le_of_tendsto_of_tendsto' (htest φ).abs
      ((scale.mul_const (C φ)).mul htr.norm) (fun n => robin n φ)
    simpa using h
  have hnorm := hU.norm
  simp only [norm, unique ht hf, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

#print axioms normalized

end NonLocalLib.Application.I4Blowup
