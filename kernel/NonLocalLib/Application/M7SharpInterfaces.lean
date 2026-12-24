module

public import NonLocalLib.Application.M7Sign
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Obstacle Filter

namespace NonLocalLib.Application.M7.Sign

/-!
# M7 · Pure phases from the continuous-time obstacle equation

For the sign, only the second equation of (P) is needed. The spatial
calculation proving the single-step sign rule works at almost every time.
The driving field is computed from the actual convolution on the whole
interaction domain. The two-phase conclusion holds in the product measure.
-/

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {ν : Measure X} [IsFiniteMeasure ν] {τ : Measure T}
    {K : X → X → ℝ} {Ω : Set X} {u w : T → X → ℝ}

-- claim: M7-result-1@2
/-- Theorem 4.3 and (4.10), p. 21, for the spatial variational inequality
(P), p. 10, satisfied almost everywhere in time. Both choices of exterior
are covered. No pointwise complementarity or sign rule is required as
an input. The null-set hypothesis is only needed for the last assertion. -/
theorem sharp (h : Kernel ν K) (hΩ : MeasurableSet Ω) {c : ℝ}
    (gap : ∀ᵐ x ∂ν.restrict Ω, (∫ y, K x y ∂ν) = c)
    (extend : ∀ v : X → ℝ, Measurable v → MemLp v 2 (ν.restrict Ω) →
      ∃ z : X → ℝ, Measurable z ∧ MemLp z 2 ν ∧
        (∀ᵐ x ∂ν.restrict Ωᶜ, op ν K z x = 0) ∧ z =ᵐ[ν.restrict Ω] v)
    (m : Measurable (Function.uncurry u)) (n : Measurable (Function.uncurry w))
    (weak : ∀ᵐ t ∂τ, Admissible ν Ω K (u t) ∧ MemLp (w t) 2 (ν.restrict Ω) ∧
      ∀ z, Admissible ν Ω K z →
        0 ≤ form ν K (u t) (z - u t) + ∫ x in Ω, (-c * u t x - w t x) * (z x - u t x) ∂ν) :
    (∀ᵐ t ∂τ, ∀ᵐ x ∂ν.restrict Ω,
      (0 < driving ν K (u t) (w t) x → u t x = 1) ∧
      (driving ν K (u t) (w t) x < 0 → u t x = -1) ∧
      (driving ν K (u t) (w t) x = 0 → u t x ∈ Icc (-1:ℝ) 1)) ∧
    ((∀ᵐ t ∂τ, (ν.restrict Ω) {x | driving ν K (u t) (w t) x = 0} = 0) →
      ∀ᵐ z ∂τ.prod (ν.restrict Ω), u z.1 z.2 = 1 ∨ u z.1 z.2 = -1) := by
  have mw (t : T) : Measurable (w t) := n.comp (measurable_const.prodMk measurable_id)
  have u1 : MeasurableSet {z : T × X | u z.1 z.2 = 1} :=
    measurableSet_eq_fun m measurable_const
  have un : MeasurableSet {z : T × X | u z.1 z.2 = -1} :=
    measurableSet_eq_fun m measurable_const
  constructor
  · filter_upwards [weak] with t ht
    exact (zeroGap h hΩ gap extend ht.1 (mw t) ht.2.1 ht.2.2).1
  intro e
  apply (Measure.ae_prod_iff_ae_ae (u1.union un)).mpr
  filter_upwards [weak,e] with t ht he
  exact (zeroGap h hΩ gap extend ht.1 (mw t) ht.2.1 ht.2.2).2.2 he

#print axioms sharp

end NonLocalLib.Application.M7.Sign
end
