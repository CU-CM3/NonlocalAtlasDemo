module

public import NonLocalLib.Kernel.EffectiveWeight

/-!
# E3 · The general scalar law and a signed energy estimate

Kuusi, Mingione and Sire, §1.5 and Theorem 2.1 (PDF pp. 9–11).
Use w(x,y) = |x-y|^(-n-sp) off the diagonal, with the weights set
to zero on the diagonal. Use the two restrictions of volume to the
ball and its complement. The bounded row integral is precisely the
exterior tail without radial normalization.
-/

public section
namespace NonLocalLib.Application.E3
open MeasureTheory NonLocalLib.Kernel SignedTest EffectiveWeight
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν]
    {u φ : X → ℝ} {k w : X → X → ℝ} {Φ : ℝ → ℝ} {p L B : ℝ}

-- claim: E3-t2-1@1
/-- From (1.3)–(1.4) and the weak test with u |φ|^p, derive the
weighted fractional energy estimate. The scalar law and the kernel
can be asymmetric. Both signs of u and φ are allowed. Finiteness,
the exterior bound B, and availability of this Sobolev test are
assumptions. The approximation of weak tests is not formalized. -/
theorem signedEnergy (hp : 1 < p) (a : Law Φ p L) (e : Elliptic k w L)
    (d : FiniteTest μ ν p u φ (adjusted k Φ p u) w B)
    (weak : (∫ z : X × X, k z.1 z.2 * Φ (u z.1-u z.2) *
      (v p u φ z.1 - v p u φ z.2) ∂(μ+ν).prod (μ+ν)) = 0) :
    (∫ z, energy p u φ w z ∂μ.prod μ) ≤ 2^p * (L*L) *
      ((L*L) * (cost p * (∫ z, residual p u φ w z ∂μ.prod μ) +
        4 * B * ∫ x, weighted p u φ x ∂μ)) := by
  rw [← identity hp a (v p u φ) (k := k) (u := u)] at weak
  simpa using localize hp (comparable a e u) d weak.le

#print axioms signedEnergy

end NonLocalLib.Application.E3
