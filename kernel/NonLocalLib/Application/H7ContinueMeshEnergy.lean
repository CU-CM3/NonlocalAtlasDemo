module

public import NonLocalLib.Application.H7ContinueMeshSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Construction of the Dirichlet inverse from the energy embedding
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

  {j : G →L[ℝ] H} {F : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H}

/-- The variational definition of the homogeneous Dirichlet operator.
G is the energy space, with inner product the integral of the gradient
pairing. The inclusion into L² is j. -/
def WeakGraph (j : G →L[ℝ] H) : Set (H × H) :=
  {p | ∃ v, j v = p.1 ∧ ∀ w, ⟪p.2,j w⟫ = ⟪v,w⟫}

/-- The domain identity used by Jin, Lazarov and Zhou, p. 15:
D(A) = H² ∩ H¹₀ and A is minus the Laplacian.
The Sobolev space uses the completed-derivative representation. -/
structure EnergySpace (R : Polytope d) (j : G →L[ℝ] H) where
  represent : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H
  norm_sq : ∀ (f : Plane d → ℝ) (hf : Continuous f),
    ‖represent (R.clip f hf)‖^2 = ∫ x in R.body, (f x)^2
  injective : Function.Injective j
  dense : DenseRange j
  domain : WeakGraph j = StrongGraph represent

variable [CompleteSpace H] [CompleteSpace G]

def poisson (j : G →L[ℝ] H) : H →L[ℝ] H := j.comp j.adjoint

theorem poisson_weak (y x : H) : poisson j x = y ↔ (y,x) ∈ WeakGraph j := by
  constructor
  · intro h
    exact ⟨j.adjoint x,h,fun w => (j.adjoint_inner_left w x).symm⟩
  · rintro ⟨v,hv,h⟩
    have he : j.adjoint x = v := ext_inner_right ℝ fun w => (j.adjoint_inner_left w x).trans (h w)
    change j (j.adjoint x) = y
    exact (congrArg j he).trans hv

theorem EnergySpace.sobolev (Z : EnergySpace R j) (y x : H) :
    poisson j x = y ↔ (y,x) ∈ StrongGraph Z.represent := by
  rw [poisson_weak,Z.domain]

theorem EnergySpace.graph_closure (Z : EnergySpace R j) (y x : H) :
    poisson j x = y ↔ (y,x) ∈ closure (Set.range (fun f : DirichletTest R =>
      (Z.represent (R.clip f.value f.value_cont),
        -Z.represent (R.clip f.laplace f.laplace_cont)))) := by
  refine ⟨fun h => strong_subset ((Z.sobolev _ _).mp h),?_⟩
  intro h
  have hc : IsClosed {p : H × H | poisson j p.2 = p.1} :=
    isClosed_eq ((poisson j).continuous.comp continuous_snd) continuous_fst
  refine closure_minimal ?_ hc h
  rintro _ ⟨f,rfl⟩
  exact (Z.sobolev _ _).mpr f.in_graph

def EnergySpace.realize (Z : EnergySpace R j) :
    Dirichlet R (poisson j) (Function.invFun j) where
  represent := Z.represent
  norm_sq := Z.norm_sq
  domain := Set.range j
  dense := Z.dense
  range x := ⟨j.adjoint x,rfl⟩
  weak := by
    rintro x _ ⟨w,rfl⟩
    change ⟪x,j w⟫ = ⟪Function.invFun j (j (j.adjoint x)),Function.invFun j (j w)⟫
    rw [Function.leftInverse_invFun Z.injective _,Function.leftInverse_invFun Z.injective _,
      j.adjoint_inner_left]
  core x y := Z.graph_closure y x

#print axioms EnergySpace.graph_closure
#print axioms EnergySpace.realize

end NonLocalLib.Application.H7Continue
