import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct

/-!
# C2 · Du, Gunzburger, Lehoucq & Zhou (2011 manuscript)

At a pair of points, let K be a linear map on the field value.
For divergence this is dotting with α, for gradient it is scaling β,
and for curl it is crossing with γ.  The proof separates the pointwise
transpose from the analytic change of variables. Each transpose is
checked below. Integrability and operator domains remain application-specific.

把每个点对上的运算写成线性映射 K。三种转置逐一证明，可积性仍需验证。
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Nonlocal.C2

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pointwise linear operation, with the two identities needed by Fubini.
    反对称性和转置关系均随具体点对算子给出。 -/
structure EdgeKernel (X E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  act : X → X → E →ₗ[ℝ] F
  adj : X → X → F →ₗ[ℝ] E
  anti : ∀ x y e, act y x e = -act x y e
  transpose : ∀ x y v e, ⟪v, act x y e⟫ = ⟪adj x y v, e⟫

/-- Divergence: pairing with α transposes to scaling α. -/
def divergence (α : X → X → E) (skew : ∀ x y, α y x = -α x y) :
    EdgeKernel X E ℝ where
  act x y := innerₗ E (α x y)
  adj x y := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (α x y)
  anti x y e := by
    change ⟪α y x, e⟫ = -⟪α x y, e⟫
    rw [skew x y, inner_neg_left]
  transpose x y v e := by
    change ⟪v, ⟪α x y, e⟫⟫ = ⟪v • α x y, e⟫
    rw [real_inner_smul_left]
    exact mul_comm ⟪α x y, e⟫ v

/-- Gradient: scaling β transposes to pairing with β. -/
def gradient (β : X → X → E) (skew : ∀ x y, β y x = -β x y) :
    EdgeKernel X ℝ E where
  act x y := (divergence β skew).adj x y
  adj x y := (divergence β skew).act x y
  anti x y e := by
    change e • β y x = -(e • β x y)
    rw [skew x y, smul_neg]
  transpose x y v e := by
    rw [real_inner_comm, real_inner_comm e, (divergence β skew).transpose]

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Mathlib's cross product, transported to Euclidean three-space. -/
def crossLeft (g : Vec3) : Vec3 →ₗ[ℝ] Vec3 :=
  let coords := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  coords.symm.toLinearMap.comp ((crossProduct (coords g)).comp coords.toLinearMap)

/-- Curl: the transpose changes sign. In the adjoint formula this
    gives γ × (w(y) − w(x)), with the difference in reversed order. -/
def curl (γ : X → X → Vec3) (skew : ∀ x y, γ y x = -γ x y) :
    EdgeKernel X Vec3 Vec3 where
  act x y := crossLeft (γ x y)
  adj x y := -crossLeft (γ x y)
  anti x y e := by
    rw [skew x y]
    simp only [crossLeft, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg,
      LinearMap.neg_apply]
  transpose x y v e := by
    rw [LinearMap.neg_apply, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
    change (crossProduct (γ x y).ofLp e.ofLp) ⬝ᵥ v.ofLp =
      -(e.ofLp ⬝ᵥ crossProduct (γ x y).ofLp v.ofLp)
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← dotProduct_neg, cross_anticomm]

-- claim: C2-T3.1@1
/-- Adjoint pairing, manuscript pp. 7–8. The reversed edge contributes
    the minus sign. The second field has two arguments and need not be symmetric.
    反对称核使第二项换元后产生负号，双点场本身无须对称。 -/
theorem adjointPairing [CompleteSpace F] (μ : Measure X) [SFinite μ]
    (K : EdgeKernel X E F) (u : X → F) (f : X → X → E)
    (flux : Integrable (fun z : X × X => K.act z.1 z.2 (f z.1 z.2 + f z.2 z.1)) (μ.prod μ))
    (forward : Integrable (fun z : X × X => ⟪u z.1, K.act z.1 z.2 (f z.1 z.2)⟫) (μ.prod μ))
    (reverse : Integrable (fun z : X × X => ⟪u z.2, K.act z.1 z.2 (f z.1 z.2)⟫) (μ.prod μ)) :
    (∫ x, ⟪u x, ∫ y, K.act x y (f x y + f y x) ∂μ⟫ ∂μ) =
      ∫ z : X × X, ⟪K.adj z.1 z.2 (u z.1 - u z.2), f z.1 z.2⟫ ∂μ.prod μ := by
  let a := fun z : X × X => ⟪u z.1, K.act z.1 z.2 (f z.1 z.2)⟫
  let b := fun z : X × X => ⟪u z.2, K.act z.1 z.2 (f z.1 z.2)⟫
  have ha : Integrable a (μ.prod μ) := forward
  have hb : Integrable b (μ.prod μ) := reverse
  have hs : Integrable (fun z : X × X => b z.swap) (μ.prod μ) := reverse.swap
  calc
    _ = ∫ x, ∫ y, ⟪u x, K.act x y (f x y + f y x)⟫ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [flux.prod_right_ae] with x hx
      exact ((innerSL ℝ (u x)).integral_comp_comm hx).symm
    _ = ∫ z, a z - b z.swap ∂μ.prod μ := by
      rw [integral_prod (fun z => a z - b z.swap) (ha.sub hs)]
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      change ⟪u x, K.act x y (f x y + f y x)⟫ =
        ⟪u x, K.act x y (f x y)⟫ - ⟪u x, K.act y x (f y x)⟫
      rw [map_add, inner_add_right, K.anti x y, inner_neg_right, sub_neg_eq_add]
    _ = ∫ z, a z - b z ∂μ.prod μ := by
      rw [integral_sub ha hs, integral_sub ha hb]
      exact congrArg (fun t => (∫ z, a z ∂μ.prod μ) - t) (integral_prod_swap b)
    _ = _ := by
      simp only [a, b, ← K.transpose, inner_sub_left]

#print axioms adjointPairing

-- claim: C2-T4.1@1
/-- Gauss identity, manuscript pp. 13–14. Let s and c be the measures
    restricted to the interior and its interaction region. Only the
    interior–exterior exchange survives, with the outer integral over s.
    内部点对逐对抵消，保留预印本的内域通量约定。 -/
theorem volumeFlux (s c : Measure X) [SFinite s] [SFinite c]
    (K : EdgeKernel X E F) (f : X → X → E)
    (inside : Integrable (fun z : X × X => K.act z.1 z.2 (f z.1 z.2 + f z.2 z.1)) (s.prod s))
    (cross : Integrable (fun z : X × X => K.act z.1 z.2 (f z.1 z.2 + f z.2 z.1)) (s.prod c)) :
    (∫ x, ∫ y, K.act x y (f x y + f y x) ∂(s + c) ∂s) =
      ∫ x, ∫ y, K.act x y (f x y + f y x) ∂c ∂s := by
  let q := fun z : X × X => K.act z.1 z.2 (f z.1 z.2 + f z.2 z.1)
  have reverse : ∀ z, q z.swap = -q z := by
    rintro ⟨x, y⟩
    change K.act y x (f y x + f x y) = -K.act x y (f x y + f y x)
    rw [K.anti x y, add_comm]
  have cancel : (∫ z, q z ∂s.prod s) = 0 := by
    apply (self_eq_neg ℝ F).mp
    calc
      _ = ∫ z, q z.swap ∂s.prod s := (integral_prod_swap q).symm
      _ = _ := by simp_rw [reverse, integral_neg]
  have total : Integrable q (s.prod (s + c)) := by
    rw [Measure.prod_add]
    exact inside.add_measure cross
  change (∫ x, ∫ y, q (x, y) ∂(s + c) ∂s) = ∫ x, ∫ y, q (x, y) ∂c ∂s
  rw [← integral_prod q total, ← integral_prod q cross, Measure.prod_add,
    integral_add_measure inside cross, cancel, zero_add]

#print axioms volumeFlux

end Nonlocal.C2
