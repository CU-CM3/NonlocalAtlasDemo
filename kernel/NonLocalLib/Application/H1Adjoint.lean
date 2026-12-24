module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# H1 · Passing the adjoint identity through the history limit

arXiv:1810.08788v1, Theorem 4.10, PDF pp. 21–23.
-/

public section
namespace NonLocalLib.Application.H1Adjoint
open MeasureTheory Filter Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pair bounded a.e. approximations with a fixed integrable test
on a possibly infinite measure space. -/
theorem pairing {μ : Measure X} {U : ℕ → X → ℝ} {u φ : X → ℝ} {C : ℝ}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (u x)))
    (hm : ∀ n, AEStronglyMeasurable (U n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖U n x‖ ≤ C) (hp : Integrable φ μ) :
    Tendsto (fun n => ∫ x, U n x * φ x ∂μ)
      atTop (𝓝 (∫ x, u x * φ x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖φ x‖)
    (fun n => (hm n).mul hp.aestronglyMeasurable) (hp.norm.const_mul C) ?_ ?_
  · intro n
    filter_upwards [hb n] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · filter_upwards [ht] with x hx
    exact hx.mul_const _

-- claim: H1-t4-10@1
/-- Pass the weak identity to the limit separately on the past X
and the positive-time cylinder Y. Let A and B be the restrictions
of the adjoint test and v the forcing test. Only integrability of
A is required over the unbounded past. The a.e. convergence and
bounds, construction of the stochastic solutions, Sobolev regularity
and integrability properties of the adjoint remain inputs. -/
theorem history_limit {μ : Measure X} {ν : Measure Y}
    {H : ℕ → X → ℝ} {h A : X → ℝ}
    {U F : ℕ → Y → ℝ} {u f B v : Y → ℝ} {M N K : ℝ}
    (hh : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    (hu : ∀ᵐ y ∂ν, Tendsto (fun n => U n y) atTop (𝓝 (u y)))
    (hf : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (mh : ∀ n, AEStronglyMeasurable (H n) μ)
    (mu : ∀ n, AEStronglyMeasurable (U n) ν)
    (mf : ∀ n, AEStronglyMeasurable (F n) ν)
    (bh : ∀ n, ∀ᵐ x ∂μ, ‖H n x‖ ≤ M)
    (bu : ∀ n, ∀ᵐ y ∂ν, ‖U n y‖ ≤ N)
    (bf : ∀ n, ∀ᵐ y ∂ν, ‖F n y‖ ≤ K)
    (ha : Integrable A μ) (hb : Integrable B ν) (hv : Integrable v ν)
    (weak : ∀ n, (∫ x, H n x * A x ∂μ) + (∫ y, U n y * B y ∂ν) =
      ∫ y, F n y * v y ∂ν) :
    (∫ x, h x * A x ∂μ) + (∫ y, u y * B y ∂ν) = ∫ y, f y * v y ∂ν := by
  have t := (pairing hh mh bh ha).add (pairing hu mu bu hb)
  exact tendsto_nhds_unique (t.congr' (Eventually.of_forall weak)) (pairing hf mf bf hv)

#print axioms history_limit

end NonLocalLib.Application.H1Adjoint
