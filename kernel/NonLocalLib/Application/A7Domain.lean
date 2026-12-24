module

public import NonLocalLib.Kernel.Jump
public import NonLocalLib.Kernel.Flow
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A7 · Restriction to a finite-volume domain

The state is already restricted to Ω: take the measure to be volume
restricted to Ω. For a bounded pair kernel J(x−y), zero values on the
complement give the gain minus identity operator. Suppressing jumps to
the exterior instead yields the gain minus its in-domain loss.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7Domain
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def killed (a : Jump.Rate X) (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  Jump.generator a (Jump.zero X) μ - ContinuousLinearMap.id ℝ _

theorem killed_ae (a : Jump.Rate X) (u : Lp ℝ 1 μ) :
    ∀ᵐ x ∂μ, killed a μ u x = (∫ y, a.k x y * u y ∂μ) - u x := by
  filter_upwards [Lp.coeFn_sub (Jump.act a (Jump.zero X) u) u,
    Jump.act_ae a (Jump.zero X) u] with x hx hj
  change (Jump.act a (Jump.zero X) u - u) x = _
  rw [hx, Pi.sub_apply, hj]
  simp only [Interaction.net, Jump.transfer, Jump.zero, zero_mul, sub_zero]

-- claim: A7-t3-1@1
/-- Zero-exterior model, mass-one loss and a bounded measurable restricted
kernel. Work directly in L¹ on a finite measure space. Construct the
integral solution, identify its generator almost everywhere and prove
uniqueness for all nonnegative times. Journal text not rechecked. -/
theorem dirichlet (a : Jump.Rate X) (u : Lp ℝ 1 μ) :
    ∃ v, Mild (killed a μ) u v ∧ (∀ w, Mild (killed a μ) u w → EqOn w v (Ici 0)) ∧
      ∀ t : ℝ, ∀ᵐ x ∂μ, killed a μ (v t) x = (∫ y, a.k x y * v t y ∂μ) - v t x :=
  ⟨_, evolves _ _, fun _ h => h.unique, fun _ => killed_ae _ _⟩

#print axioms dirichlet

-- claim: A7-t4-1@1
/-- Restricted-interaction model for a bounded measurable symmetric
kernel. Derive the mass identity from antisymmetry and Fubini. The data
need only belong to real L¹. Journal text not rechecked. -/
theorem neumann (a : Jump.Rate X) (hs : ∀ x y, a.k x y = a.k y x) (u : Lp ℝ 1 μ) :
    ∃ v, Mild (Jump.generator a a μ) u v ∧
      (∀ w, Mild (Jump.generator a a μ) u w → EqOn w v (Ici 0)) ∧
      ∀ t, 0 ≤ t → (∫ x, v t x ∂μ) = ∫ x, u x ∂μ :=
  ⟨_, evolves _ _, fun _ h => h.unique, fun _ ht => Jump.mass a a hs u ht⟩

#print axioms neumann

open Interaction Interaction.Scalar

-- claim: A7-t4-2@1
/-- L² part for the centered solution. Given a differentiable trajectory
with the specified restricted jump equation, integrable pair testing and
the Rayleigh gap on its values, derive exponential decay by symmetrizing
the actual interaction. This does not establish the gap or uniform decay. -/
theorem neumannDecay (k : X → X → ℝ) (hs : ∀ x y, k y x = k x y)
    {T β : ℝ} (ht : 0 ≤ T) (u : ℝ → Lp ℝ 2 μ) (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt u v t ∧
      (∀ᵐ x ∂μ, (v : Lp ℝ 2 μ) x = -net μ (bond k (⇑(u t))) x) ∧
      Integrable (Function.uncurry (weighted k (⇑(u t)) (⇑(u t)))) (μ.prod μ) ∧
      β * ‖u t‖^2 ≤ Interaction.Scalar.dirichlet μ k (⇑(u t)) (⇑(u t))) :
    ‖u T‖ ≤ Real.exp (-β * T) * ‖u 0‖ := by
  refine Flow.decay ht u hc ?_
  intro t h
  obtain ⟨v, hv, eq, hi, hg⟩ := hd t h
  refine ⟨v, hv, ?_⟩
  rw [L2.inner_def, neg_mul]
  apply le_trans _ (neg_le_neg hg)
  rw [← pairing hs hi, ← integral_neg]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [hx, Real.inner_apply, mul_neg]

#print axioms neumannDecay

-- claim: A7-t2@1
/-- Zero-exterior L² estimate. The interaction integral over the domain
is augmented by a killing potential q, the mass lost to the exterior.
Assume the differential equation and the combined Rayleigh bound. The
principal eigenfunction limit is outside this estimate. -/
theorem killedDecay (k : X → X → ℝ) (q : X → ℝ) (hs : ∀ x y, k y x = k x y)
    {T lam : ℝ} (ht : 0 ≤ T) (u : ℝ → Lp ℝ 2 μ) (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ v : Lp ℝ 2 μ, HasDerivAt u v t ∧
      (∀ᵐ x ∂μ, v x = -(net μ (bond k (⇑(u t))) x + q x * u t x)) ∧
      Integrable (Function.uncurry (weighted k (⇑(u t)) (⇑(u t)))) (μ.prod μ) ∧
      Integrable (fun x => q x * (u t x)^2) μ ∧
      lam * ‖u t‖^2 ≤ Interaction.Scalar.dirichlet μ k (⇑(u t)) (⇑(u t)) +
        ∫ x, q x * (u t x)^2 ∂μ) :
    ‖u T‖ ≤ Real.exp (-lam * T) * ‖u 0‖ := by
  refine Flow.decay ht u hc ?_
  intro t h
  obtain ⟨v, hv, eq, hi, hq, hg⟩ := hd t h
  refine ⟨v, hv, ?_⟩
  rw [L2.inner_def, neg_mul]
  apply le_trans _ (neg_le_neg hg)
  have hi' : Integrable (fun x => u t x * net μ (bond k (⇑(u t))) x) μ := by
    simpa only [Function.uncurry_apply_pair, weighted, net, integral_const_mul] using
      hi.integral_prod_left
  rw [← pairing hs hi, ← integral_add hi' hq, ← integral_neg]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [hx, Real.inner_apply, mul_neg, mul_add, mul_left_comm (u t x) (q x), sq]

#print axioms killedDecay

end NonLocalLib.Application.A7Domain
