module

public import NonLocalLib.Kernel.CompactUpgrade
public import NonLocalLib.Kernel.ACGrowth
public import NonLocalLib.Kernel.WeakClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# M10 · Periodic phase-field convergence with convection

Davoli et al., Ann. I. H. Poincaré AN 37 (2020), 627–651. We separate
the compactness, graph and stability arguments. In particular an
interpolation constant chosen for δ need not be uniform as δ tends to zero.
-/

public section
namespace NonLocalLib.Application.M10
open Filter Topology Set MeasureTheory NonLocalLib.Kernel

-- claim: M10-t2-1@1
/-- Section 3.4, pp. 644–645. Y is the squared dual error plus the retained
dissipation. Given the tested balance, use the interpolation estimate to
absorb the L² error n² and complete the square in both transport products.
B and F integrate the resulting coefficient and the velocity difference.
Establishing the tested PDE inequality and solvability is separate. -/
theorem transport {T L : ℝ} (ht : 0 ≤ T)
    (Y B F n d e b a s : ℝ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (ac : AbsolutelyContinuousOnInterval Y 0 T)
    (ab : AbsolutelyContinuousOnInterval B 0 T) (b0 : B 0 = 0)
    (af : AbsolutelyContinuousOnInterval F 0 T) (f0 : F 0 = 0)
    (balance : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      d t ^ 2 ≤ Y t ∧ F t ≤ F T ∧ deriv F t = s t ^ 2 ∧
      deriv B t = C + b t ^ 2 + a t ^ 2 ∧
      (L + 1) * n t ^ 2 ≤ e t + C * d t ^ 2 ∧
      deriv Y t + e t ≤ L * n t ^ 2 + 2 * n t * (b t * d t) + 2 * s t * (a t * d t)) :
    Y T ≤ Real.exp (B T) * (Y 0 + F T) := by
  apply ACGrowth.budget ht ac ab b0 af f0
  filter_upwards [balance] with t h
  obtain ⟨hd, hf, df, db, hi, hy⟩ := h
  rw [df, db]
  have rate : 0 ≤ C + b t ^ 2 + a t ^ 2 := by positivity
  refine ⟨hf, rate, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hd rate, hi, hy, sq_nonneg (n t - b t * d t),
    sq_nonneg (s t - a t * d t)]

#print axioms transport

variable {ι : Type*} {l : Filter ι}

-- claim: M10-t2-2@1
/-- Equation (4.8), printed p. 646. Simultaneously upgrade the L²-in-time
and continuous-path limits using the two branches of Lemma 4. Each
interpolation estimate here already incorporates the uniform energy bound
(4.1). The weaker convergences (4.2) are inputs. -/
theorem twoStrongLimits {U V X Y : Type*}
    [MetricSpace U] [MetricSpace V] [MetricSpace X] [MetricSpace Y]
    {u : ι → U} {v : ι → V} {x : ι → X} {y : ι → Y}
    {u₀ : U} {v₀ : V} {x₀ : X} {y₀ : Y} {M : ℝ} (hM : 0 ≤ M)
    (l2 : Tendsto x l (𝓝 x₀)) (dual : Tendsto y l (𝓝 y₀))
    (spatial : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ i in l,
      dist (u i) u₀ ^ 2 ≤ δ * M + C * dist (x i) x₀ ^ 2)
    (uniform : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ i in l,
      dist (v i) v₀ ^ 2 ≤ δ * M + C * dist (y i) y₀ ^ 2) :
    Tendsto u l (𝓝 u₀) ∧ Tendsto v l (𝓝 v₀) :=
  ⟨CompactUpgrade.strong hM l2 spatial, CompactUpgrade.strong hM dual uniform⟩

#print axioms twoStrongLimits

-- claim: M10-t2-2@1
/-- Strong-weak graph passage following (4.8) in the space-time space.
The lifted graph must be maximal monotone. Given a uniform dual bound and
convergence against dense tests, identify the weak limit as a selection at
the strong phase limit. No identification of the Laplacian is implicit. -/
theorem graphPassage [l.NeBot] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → StrongDual ℝ X → Prop} (hg : WeakClosure.MaximalGraph G)
    (u : ι → X) (p : ι → StrongDual ℝ X) {u₀ : X} (p₀ : StrongDual ℝ X)
    (graph : ∀ᶠ i in l, G (u i) (p i)) (lim : Tendsto u l (𝓝 u₀))
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ᶠ i in l, ‖p i‖ ≤ C)
    {D : Set X} (dense : Dense D)
    (test : ∀ z ∈ D, Tendsto (fun i => p i z) l (𝓝 (p₀ z))) : G u₀ p₀ :=
  WeakClosure.graphLimit hg u p graph bound lim (WeakClosure.denseTests p p₀ hc bound dense test)

#print axioms graphPassage

-- claim: M10-t2-3@1
/-- Section 5, (5.2) to (5.3). Gronwall closure for the derivative
estimate. Y majorizes the dual derivative and the accumulated energy. The
last interpolation bound converts this energy into a space-time L² bound.
Justifying time differentiation of the approximants is an additional task. -/
theorem derivativeBound {T A R δ : ℝ} (ht : 0 ≤ T) (hδ : 0 ≤ δ)
    (Y B : ℝ → ℝ) (ac : AbsolutelyContinuousOnInterval Y 0 T)
    (ab : AbsolutelyContinuousOnInterval B 0 T) (b0 : B 0 = 0)
    (budget : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv Y t ≤ deriv B t * Y t)
    (interp : A ^ 2 ≤ δ * Y T + R) :
    Y T ≤ Real.exp (B T) * Y 0 ∧ A ^ 2 ≤ δ * (Real.exp (B T) * Y 0) + R := by
  have g := ACGrowth.variableRate ht ac ab b0 budget
  exact ⟨g, interp.trans (add_le_add_left (mul_le_mul_of_nonneg_left g hδ) _)⟩

#print axioms derivativeBound

-- claim: M10-t2-4@1
/-- End of Section 5, printed p. 649. Transfer the tested identity for
the time derivative to the weak-star limit on the whole predual. Here S z
is the signed time derivative of the test. Its domain must be dense.
The uniform estimate and the distributional identity are inputs. -/
theorem weakDerivative {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (d : ι → StrongDual ℝ X) (d₀ : StrongDual ℝ X) (u : ι → Z) {u₀ : Z}
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ᶠ i in l, ‖d i‖ ≤ C) (lim : Tendsto u l (𝓝 u₀))
    {D : Set X} (dense : Dense D) (S : X → StrongDual ℝ Z)
    (weak : ∀ z ∈ D, ∀ᶠ i in l, d i z = S z (u i))
    (identify : ∀ z ∈ D, d₀ z = S z u₀) :
    Tendsto (fun i => StrongDual.toWeakDual (d i)) l (𝓝 (StrongDual.toWeakDual d₀)) := by
  apply WeakClosure.denseTests d d₀ hc bound dense
  intro z hz
  rw [identify z hz]
  apply (((S z).continuous.tendsto _).comp lim).congr'
  filter_upwards [weak z hz] with i h
  exact h.symm

#print axioms weakDerivative

end NonLocalLib.Application.M10
