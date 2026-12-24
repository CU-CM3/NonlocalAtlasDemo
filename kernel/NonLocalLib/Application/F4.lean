module

public import NonLocalLib.Kernel.PucciComparison
public import NonLocalLib.Kernel.LevelDecay

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Module NonLocalLib.Kernel.Pucci

namespace NonLocalLib.Application.F4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {a b σ θ : ℝ} {u v f g : E → ℝ} {Ω : Set E}

-- claim: F4-t5-9@1
/-- Theorem 5.9 for the explicit upper extremal operator (3.4), when the
inequalities are pointwise and all three integrands converge absolutely.
The proof derives the difference inequality from the two slopes of the
positive and negative parts inside the integral. Passing to viscosity
solutions or an arbitrary elliptic operator is outside this result. -/
theorem upperDifference (hab : a ≤ b) (hs : σ ∈ Ioo 0 2)
    (hi : ∀ x ∈ Ω, Integrable (integrand b a σ u x) ∧ Integrable (integrand b a σ v x) ∧
      Integrable (integrand b a σ (u-v) x))
    (hu : ∀ x ∈ Ω, f x ≤ extremal b a σ u x)
    (hv : ∀ x ∈ Ω, extremal b a σ v x ≤ g x) :
    ∀ x ∈ Ω, f x - g x ≤ extremal b a σ (u-v) x := by
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := hi x hx
  exact (sub_le_sub (hu x hx) (hv x hx)).trans (difference hab hs.2.le h₁ h₂ h₃)

#print axioms upperDifference

-- claim: F4-t5-2@1
/-- Theorem 5.2, comparison for the pointwise upper extremal operator with
a strictly positive lower kernel constant. Attain the maximum on the closure
and prove strict negativity there using the exterior tail. Assume the three
integrals converge absolutely at every tested point. This treats the explicit
fractional kernel and leaves general viscosity comparison and the abstract
barrier condition to a separate proof. -/
theorem exteriorComparison [Nontrivial E] (ha : 0 < a) (hab : a ≤ b) (hs : σ ∈ Ioo 0 2)
    (hb : Bornology.IsBounded Ω)
    (hu : UpperSemicontinuousOn u (closure Ω)) (hv : LowerSemicontinuousOn v (closure Ω))
    (hext : ∀ x ∉ Ω, u x ≤ v x)
    (hi : ∀ x ∈ Ω, Integrable (integrand b a σ u x) ∧ Integrable (integrand b a σ v x) ∧
      Integrable (integrand b a σ (u-v) x))
    (h₁ : ∀ x ∈ Ω, f x ≤ extremal b a σ u x)
    (h₂ : ∀ x ∈ Ω, extremal b a σ v x ≤ f x) :
    ∀ x ∈ Ω, u x ≤ v x := by
  have h := comparison ha hab hs.2 hb hu hv hext (by
    intro x hx
    obtain ⟨hu', hv', hd⟩ := hi x hx
    exact ⟨hu', hv', hd, (h₂ x hx).trans (h₁ x hx)⟩)
  exact fun x _ => h x

#print axioms exteriorComparison

-- claim: F4-t10-3@1
/-- Theorem 10.3, interpolation of the geometric level estimate. The input
assumes that the bound of the form in Lemma 10.2 has already been transferred
from cubes to the unit ball for normalized pointwise supersolutions. Recover
the positive exponent and an explicit constant for all positive thresholds.
The measure iteration and the covering argument are still required. -/
theorem unitDistribution {A M q : ℝ} (hA : 0 ≤ A)
    (hb : volume.real (ball (0:E) 1) ≤ A) (hM : 1 < M) (hq : q ∈ Ioo 0 1)
    (hg : ∀ v : E → ℝ, Super a b σ θ 1 v → v 0 ≤ 1 →
      ∀ n : ℕ, tail v 1 (M ^ n) ≤ A * q ^ n) :
    0 < exponent M q ∧ UnitTail E a b σ θ (A * M ^ (exponent M q)) (exponent M q) := by
  refine ⟨exponent_pos hM hq, ?_⟩
  intro v hv hzero t ht
  exact tail_of_geometric (tail_antitone v 1) hA (fun t => (tail_le v 1 t).trans hb)
    hM hq (hg v hv hzero) ht

#print axioms unitDistribution

-- claim: F4-t10-4@1
/-- Theorem 10.4, scaling from the unit estimate of Theorem 10.3 for the
pointwise lower extremal integral (3.5). Prove dilation of the actual integral,
preservation of its convergence, the volume factor and the source scaling.
A positive offset is sent to zero to include vanishing data. The unit estimate
is an input with threshold θ in (0,1]. The viscosity formulation is not covered. -/
theorem scaledDistribution {C C₀ r p : ℝ} (h : UnitTail E a b σ θ C p)
    (hp : 0 < p) (hθ : θ ∈ Ioc 0 1) (hr : 0 < r) (hc : 0 ≤ C₀)
    (hu : Super a b σ C₀ r u) :
    ∀ t : ℝ, 0 < t → tail u r t ≤ (C * θ ^ (-p)) * r ^ finrank ℝ E *
      (u 0 + C₀ * r ^ σ) ^ p * t ^ (-p) :=
  h.scale hp hθ hr hc hu

#print axioms scaledDistribution

end NonLocalLib.Application.F4
