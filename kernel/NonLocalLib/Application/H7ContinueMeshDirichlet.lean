module

public import NonLocalLib.Application.H7ContinueMeshAssembly
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
/-!
# H7 · The Dirichlet realization and the dense test loads
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}
  {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E}

instance Polytope.bodyCompact (R : Polytope d) : CompactSpace (↥R.body) :=
  isCompact_iff_compactSpace.mp R.compact

def Polytope.clip (R : Polytope d) (f : Plane d → ℝ) (hf : Continuous f) :
    BoundedContinuousFunction (↥R.body) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => f x, hf.comp continuous_subtypeVal⟩

/-- The real Hilbert realization of the Dirichlet Laplacian.
Its graph is the closure of the negative Laplacian on smooth
zero-trace tests. The variational identity is tested on the energy
domain V, dense in the ambient L² space. The graph-core identification
is part of the realization. -/
structure Dirichlet (R : Polytope d) (S : H →L[ℝ] H) (grad : H → G) where
  represent : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H
  norm_sq : ∀ (f : Plane d → ℝ) (hf : Continuous f),
    ‖represent (R.clip f hf)‖^2 = ∫ x in R.body, (f x)^2
  domain : Set H
  dense : Dense domain
  range : ∀ x, S x ∈ domain
  weak : ∀ x y, y ∈ domain → ⟪x,y⟫ = ⟪grad (S x),grad y⟫
  core : ∀ x y, S x = y ↔
    (y,x) ∈ closure (Set.range (fun f : DirichletTest R => (represent (R.clip f.value f.value_cont),
      -represent (R.clip f.laplace f.laplace_cont))))

def Dirichlet.source (D : Dirichlet R S grad) (f : DirichletTest R) :=
  -D.represent (R.clip f.laplace f.laplace_cont)

theorem Dirichlet.solve (D : Dirichlet R S grad) (f : DirichletTest R) :
    S (D.source f) = D.represent (R.clip f.value f.value_cont) :=
  (D.core _ _).mpr (subset_closure ⟨f,rfl⟩)

theorem Dirichlet.source_sq (D : Dirichlet R S grad) (f : DirichletTest R) :
    ‖D.source f‖^2 = ∫ x in R.body, (f.laplace x)^2 := by
  rw [source,norm_neg,D.norm_sq _ f.laplace_cont]

theorem Dirichlet.dense_source (D : Dirichlet R S grad) : DenseRange D.source := by
  intro x
  have hh := (D.core x _).mp rfl
  have he : (S x,x) ∈ Prod.snd ⁻¹' closure (Set.range D.source) := by
    refine closure_minimal ?_ (isClosed_closure.preimage continuous_snd) hh
    rintro _ ⟨f,rfl⟩
    exact subset_closure ⟨f,rfl⟩
  exact he

theorem Dirichlet.inverse (D : Dirichlet R S grad) (x y : H) :
    ⟪x,S y⟫ = ⟪grad (S x),grad (S y)⟫ := D.weak x _ (D.range y)

theorem Dirichlet.injective (D : Dirichlet R S grad) : Function.Injective S := by
  intro x y h
  have he : EqOn (fun w => ⟪x,w⟫) (fun w => ⟪y,w⟫) D.domain := by
    intro w hw
    dsimp only
    rw [D.weak x w hw,D.weak y w hw,h]
  have hh := he.closure (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)
  exact ext_inner_right ℝ (fun w => hh (D.dense w))

theorem Dirichlet.energy_diff (D : Dirichlet R S grad) (x y : H) :
    ‖grad (S x)-grad (S y)‖^2 = ⟪x-y,S (x-y)⟫ := by
  rw [← real_inner_self_eq_norm_sq,map_sub,inner_sub_left,inner_sub_left,
    inner_sub_right,inner_sub_right,inner_sub_right,inner_sub_right]
  simp only [D.inverse]

theorem Dirichlet.continuous_dist (D : Dirichlet R S grad) (x : H) :
    Continuous (fun y => ‖grad (S x)-grad (S y)‖) := by
  have he : (fun y => ‖grad (S x)-grad (S y)‖) =
      fun y => Real.sqrt ⟪x-y,S (x-y)⟫ := by
    funext y
    rw [← D.energy_diff,Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  fun_prop

#print axioms Dirichlet.injective
#print axioms Dirichlet.dense_source

end NonLocalLib.Application.H7Continue
