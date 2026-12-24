module

public import NonLocalLib.Kernel.Interaction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Abel

/-!
# Nonlocal vector calculus

A single edge operation covers divergence, gradient and three-dimensional curl.
Its real transpose gives the adjoint in an integral pairing. Explicit product
integrability keeps track of when Fubini and the Bochner identities are valid.
No topology on the vertex set is required.
-/

@[expose] public section

open MeasureTheory Function
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel

variable {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A skew family of linear maps and their pointwise real transposes.
Continuity of the linear maps is unnecessary for the algebra below. -/
structure EdgeKernel (X E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  act : X → X → E →ₗ[ℝ] F
  adj : X → X → F →ₗ[ℝ] E
  anti : ∀ x y e, act y x e = -act x y e
  transpose : ∀ x y v e, ⟪v, act x y e⟫ = ⟪adj x y v, e⟫

namespace EdgeKernel

open Interaction

variable (K : EdgeKernel X E F)

/-- The oriented flux. No interchange symmetry is imposed on the two-point field. -/
def edge (f : X → X → E) (x y : X) : F := K.act x y (f x y + f y x)

/-- The point-to-edge adjoint candidate, characterized by `pairing` below. -/
def dual (u : X → F) (x y : X) : E := K.adj x y (u x - u y)

theorem edge_skew (f : X → X → E) (x y : X) : K.edge f y x = -K.edge f x y := by
  unfold edge
  rw [K.anti, add_comm]

theorem edge_eq_directed (f : X → X → E) :
    K.edge f = directed (fun x y => K.act x y (f x y)) := by
  funext x y
  rw [edge, directed, map_add, K.anti x y, sub_neg_eq_add]

theorem adj_skew (x y : X) (v : F) : K.adj y x v = -K.adj x y v := by
  apply ext_inner_right ℝ
  intro e
  rw [← K.transpose, inner_neg_left, ← K.transpose, K.anti, inner_neg_right]

theorem dual_symmetric (u : X → F) (x y : X) : K.dual u y x = K.dual u x y := by
  unfold dual
  rw [K.adj_skew, ← neg_sub (u x), map_neg, neg_neg]

@[simp] theorem dual_const (c : F) : K.dual (fun _ => c) = 0 := by
  funext x y
  change K.adj x y (c - c) = 0
  rw [sub_self, map_zero]

/-- Contract an edge with a vector. Its transpose scales that vector. -/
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

/-- Scale a vector by a scalar edge field. -/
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

/-- Mathlib's cross product transported to Euclidean three-space. -/
def crossLeft (g : Vec3) : Vec3 →ₗ[ℝ] Vec3 :=
  let coords := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  coords.symm.toLinearMap.comp ((crossProduct (coords g)).comp coords.toLinearMap)

theorem crossLeft_sub (u v w : Vec3) :
    crossLeft (u - v) w = crossLeft u w - crossLeft v w := by
  simp only [crossLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub,
    LinearMap.sub_apply]

@[simp] theorem crossLeft_self (u : Vec3) : crossLeft u u = 0 := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  rw [map_zero]
  exact cross_self u.ofLp

theorem inner_crossLeft (u v : Vec3) : ⟪crossLeft u v, u⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dot_self_cross u.ofLp v.ofLp

theorem crossLeft_twice (u v : Vec3) :
    crossLeft u (crossLeft u v) = ⟪v, u⟫ • u - ⟪u, u⟫ • v := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  rw [map_sub, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  exact cross_cross_eq_smul_sub_smul' u.ofLp u.ofLp v.ofLp

/-- The cross product is skew-adjoint. This sign reverses the difference in curl's dual. -/
def curl (γ : X → X → Vec3) (skew : ∀ x y, γ y x = -γ x y) :
    EdgeKernel X Vec3 Vec3 where
  act x y := crossLeft (γ x y)
  adj x y := -crossLeft (γ x y)
  anti x y e := by
    rw [skew x y]
    simp only [crossLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_neg,
      LinearMap.neg_apply]
  transpose x y v e := by
    rw [LinearMap.neg_apply, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
    change (crossProduct (γ x y).ofLp e.ofLp) ⬝ᵥ v.ofLp =
      -(e.ofLp ⬝ᵥ crossProduct (γ x y).ofLp v.ofLp)
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← dotProduct_neg, cross_anticomm]

theorem dual_divergence (α : X → X → E) (h : ∀ x y, α y x = -α x y)
    (u : X → ℝ) (x y : X) :
    (divergence α h).dual u x y = (u x - u y) • α x y := rfl

theorem dual_gradient (β : X → X → E) (h : ∀ x y, β y x = -β x y)
    (u : X → E) (x y : X) :
    (gradient β h).dual u x y = ⟪u x - u y, β x y⟫ := real_inner_comm _ _

theorem dual_curl (γ : X → X → Vec3) (h : ∀ x y, γ y x = -γ x y)
    (u : X → Vec3) (x y : X) :
    (curl γ h).dual u x y = crossLeft (γ x y) (u y - u x) := by
  change -(crossLeft (γ x y) (u x - u y)) = _
  rw [← map_neg, neg_sub]

section Domain

variable {Ω Γ : Set X}

theorem covers_edge (hs : Covers Ω Γ K.act) (f : X → X → E) : Covers Ω Γ (K.edge f) := by
  apply hs.of_zero
  intro x y h
  simp [edge, h]

theorem covers_divergence {α : X → X → E} (h : ∀ x y, α y x = -α x y)
    (hs : Covers Ω Γ α) : Covers Ω Γ (divergence α h).act := by
  apply hs.of_zero
  intro x y hxy
  ext e
  change ⟪α x y, e⟫ = 0
  rw [hxy, inner_zero_left]

theorem covers_gradient {β : X → X → E} (h : ∀ x y, β y x = -β x y)
    (hs : Covers Ω Γ β) : Covers Ω Γ (gradient β h).act := by
  apply hs.of_zero
  intro x y hxy
  apply LinearMap.ext
  intro e
  change e • β x y = 0
  rw [hxy, smul_zero]

theorem covers_curl {γ : X → X → Vec3} (h : ∀ x y, γ y x = -γ x y)
    (hs : Covers Ω Γ γ) : Covers Ω Γ (curl γ h).act := by
  apply hs.of_zero
  intro x y hxy
  change crossLeft (γ x y) = 0
  simp [hxy, crossLeft]

end Domain

/-- The two directed contributions on one unordered pair. -/
theorem dual_inner (u : X → F) (e : E) (x y : X) :
    ⟪K.dual u x y, e⟫ = ⟪u x, K.act x y e⟫ + ⟪u y, K.act y x e⟫ := by
  rw [dual, ← K.transpose, inner_sub_left, K.anti x y, inner_neg_right, sub_eq_add_neg]

section Pairing

variable [MeasurableSpace X] {μ ν : Measure X} {u : X → F} {f : X → X → E}
    {Ω Γ : Set X}

/-- The point operator, with the second endpoint integrated against μ. -/
def point (μ : Measure X) (f : X → X → E) : X → F := net μ (K.edge f)

/-- Sufficient hypotheses for a pairing. With μ restricted to Ω and ν ambient,
the test function u is only sampled on Ω, including for the incoming edge term. -/
structure PairIntegrable (μ ν : Measure X) (u : X → F) (f : X → X → E) : Prop where
  flux : Integrable (uncurry (K.edge f)) (μ.prod ν)
  forward : Integrable (fun z : X × X => ⟪u z.1, K.act z.1 z.2 (f z.1 z.2)⟫) (μ.prod ν)
  incoming : Integrable (fun z : X × X => ⟪u z.1, K.act z.1 z.2 (f z.2 z.1)⟫) (μ.prod ν)

variable {K}

theorem PairIntegrable.weighted (h : K.PairIntegrable μ ν u f) :
    Integrable (fun z : X × X => ⟪u z.1, K.edge f z.1 z.2⟫) (μ.prod ν) := by
  simp only [edge, map_add, inner_add_right]
  exact h.forward.add h.incoming

theorem PairIntegrable.restrict [SFinite ν] (h : K.PairIntegrable μ ν u f) (s : Set X) :
    K.PairIntegrable μ (ν.restrict s) u f :=
  ⟨restrict_right h.flux s,
    h.forward.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self),
    h.incoming.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)⟩

variable [SFinite μ]

/-- Interior interactions cancel for all three point operators. -/
theorem gauss (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (hf : Integrable (uncurry (K.edge f)) ((μ.restrict Ω).prod μ)) :
    (∫ x in Ω, K.point μ f x ∂μ) = ∫ x in Ω, K.point (μ.restrict Γ) f x ∂μ :=
  Interaction.gauss (K.covers_edge hs f) hΩ hΓ (K.edge_skew f) hf

theorem PairIntegrable.dual (h : K.PairIntegrable μ μ u f) :
    Integrable (fun z : X × X => ⟪K.dual u z.1 z.2, f z.1 z.2⟫) (μ.prod μ) := by
  have hi := h.forward.add h.incoming.swap
  apply hi.congr
  filter_upwards with z
  exact (K.dual_inner u (f z.1 z.2) z.1 z.2).symm

theorem PairIntegrable.reverse (h : K.PairIntegrable μ μ u f) :
    Integrable (fun z : X × X => ⟪u z.2, K.act z.1 z.2 (f z.1 z.2)⟫) (μ.prod μ) := by
  apply h.incoming.swap.neg.congr
  filter_upwards with z
  change -⟪u z.2, K.act z.2 z.1 (f z.1 z.2)⟫ = _
  rw [K.anti z.1 z.2, inner_neg_right, neg_neg]

variable [CompleteSpace F]

theorem test_point [SFinite ν] (hf : Integrable (uncurry (K.edge f)) (μ.prod ν))
    (u : X → F) :
    (fun x => ⟪u x, K.point ν f x⟫) =ᵐ[μ] net ν (fun x y => ⟪u x, K.edge f x y⟫) := by
  filter_upwards [hf.prod_right_ae] with x hx
  exact ((innerSL ℝ (u x)).integral_comp_comm hx).symm

theorem PairIntegrable.test [SFinite ν] (h : K.PairIntegrable μ ν u f) :
    Integrable (fun x => ⟪u x, K.point ν f x⟫) μ :=
  h.weighted.integral_prod_left.congr (test_point h.flux u).symm

/-- The adjoint pairing. The proof uses the measure-preserving endpoint swap
on μ × μ. No sign convention for inner products is implicit here. -/
theorem pairing (h : K.PairIntegrable μ μ u f) :
    (∫ x, ⟪u x, K.point μ f x⟫ ∂μ) =
      ∫ z : X × X, ⟪K.dual u z.1 z.2, f z.1 z.2⟫ ∂μ.prod μ := by
  have hdir := h.flux
  rw [K.edge_eq_directed] at hdir
  unfold point
  rw [K.edge_eq_directed]
  refine (tested_exchange (T := fun x => innerSL ℝ (u x)) hdir h.forward h.reverse).trans ?_
  simp only [dual, ← K.transpose, inner_sub_left, innerSL_apply_apply]

/-- The interior term uses two interior endpoints. The exterior term integrates
only the second endpoint over Γ. -/
theorem integration_by_parts (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω)
    (hΓ : MeasurableSet Γ) (h : K.PairIntegrable (μ.restrict Ω) μ u f) :
    (∫ x in Ω, ⟪u x, K.point μ f x⟫ ∂μ) -
      (∫ x in Ω, ∫ y in Ω, ⟪K.dual u x y, f x y⟫ ∂μ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) f x⟫ ∂μ := by
  have hw : Covers Ω Γ (fun x y => ⟪u x, K.edge f x y⟫) := by
    apply (K.covers_edge hs f).of_zero
    intro x y hxy
    rw [hxy, inner_zero_right]
  have hi := h.restrict Ω
  have he := h.restrict Γ
  have hpair := pairing hi
  rw [integral_prod _ hi.dual] at hpair
  rw [← hpair, integral_congr_ae (test_point h.flux u),
    integral_congr_ae (test_point hi.flux u), integral_congr_ae (test_point he.flux u),
    integral_net_split hw hΩ hΓ h.weighted, add_sub_cancel_left]

end Pairing

section Energy

/-- Apply the conductivity to the dual. It may depend on the ordered edge. -/
def coflux (A : X → X → E →ₗ[ℝ] E) (u : X → F) (x y : X) : E :=
  A x y (K.dual u x y)

variable [MeasurableSpace X]

/-- Ordered-pair energy. Unlike a scalar bond form with a factor 1/2,
the point operator here explicitly adds both directed edge fields. -/
def energy (μ : Measure X) (A : X → X → E →ₗ[ℝ] E) (u v : X → F) : ℝ :=
  ∫ x, ∫ y, ⟪K.dual u x y, K.coflux A v x y⟫ ∂μ ∂μ

variable {K} {A : X → X → E →ₗ[ℝ] E} {μ : Measure X} {u v : X → F} {Ω Γ : Set X}

/-- Pointwise nonnegative quadratic coefficients give nonnegative energy.
This sign lemma alone does not establish finiteness of the energy integral. -/
theorem energy_nonneg (hA : ∀ x y a, 0 ≤ ⟪a, A x y a⟫) :
    0 ≤ K.energy μ A u u :=
  integral_nonneg fun x => integral_nonneg fun y => hA x y _

/-- Symmetry in the two arguments of a bilinear form only needs symmetry
of each coefficient as a linear map. No exchange of endpoints is required. -/
theorem energy_symm (hA : ∀ x y, (A x y).IsSymmetric) :
    K.energy μ A u v = K.energy μ A v u := by
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [coflux, coflux, ← hA x y, real_inner_comm]

variable [CompleteSpace F] [SFinite μ]

/-- First Green identity for matrix, scalar or other linear coefficients. -/
theorem green_first (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (h : K.PairIntegrable (μ.restrict Ω) μ u (K.coflux A v)) :
    (∫ x in Ω, ⟪u x, K.point μ (K.coflux A v) x⟫ ∂μ) - K.energy (μ.restrict Ω) A u v =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) (K.coflux A v) x⟫ ∂μ :=
  integration_by_parts hs hΩ hΓ h

/-- Second Green identity, including integrability of the terms being subtracted. -/
theorem green_second (hs : Covers Ω Γ K.act) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (hA : ∀ x y, (A x y).IsSymmetric)
    (hu : K.PairIntegrable (μ.restrict Ω) μ u (K.coflux A v))
    (hv : K.PairIntegrable (μ.restrict Ω) μ v (K.coflux A u)) :
    (∫ x in Ω, ⟪u x, K.point μ (K.coflux A v) x⟫ -
        ⟪v x, K.point μ (K.coflux A u) x⟫ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) (K.coflux A v) x⟫ -
        ⟪v x, K.point (μ.restrict Γ) (K.coflux A u) x⟫ ∂μ := by
  rw [integral_sub hu.test hv.test, integral_sub (hu.restrict Γ).test (hv.restrict Γ).test,
    ← green_first hs hΩ hΓ hu, ← green_first hs hΩ hΓ hv, energy_symm hA]
  abel

end Energy

end EdgeKernel

end NonLocalLib.Kernel
