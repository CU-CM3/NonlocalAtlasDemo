module

public import NonLocalLib.Application.H7ContinueMeshDirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Zero-trace H² data and the negative Laplacian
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

/-- An L² value and all its first and second partial derivatives.
For the finite diagrams here, product convergence is exactly convergence
in the sum-of-squares Sobolev norm. -/
abbrev H2Data (d : ℕ) (H : Type*) := H × (Fin d → H) × (Fin d → Fin d → H)

def DirichletTest.data (F : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H)
    (f : DirichletTest R) : H2Data d H :=
  (F (R.clip f.value f.value_cont),
    fun i => F (R.clip (fun x => f.grad x i) ((EuclideanSpace.proj i).continuous.comp f.grad_cont)),
    fun i k => F (R.clip (fun x => f.second x i k) (f.second_cont i k)))

def H2Data.graph (p : H2Data d H) : H × H := (p.1,-∑ i, p.2.2 i i)

omit [InnerProductSpace ℝ H] in
theorem H2Data.continuous_graph : Continuous (H2Data.graph (d := d) (H := H)) := by
  exact continuous_fst.prodMk (continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))).neg

theorem DirichletTest.graph (f : DirichletTest R) :
    H2Data.graph (f.data F) = (F (R.clip f.value f.value_cont),
      -F (R.clip f.laplace f.laplace_cont)) := by
  have he : R.clip f.laplace f.laplace_cont =
      ∑ i, R.clip (fun x => f.second x i i) (f.second_cont i i) := by
    apply BoundedContinuousFunction.ext
    intro x
    rw [sum_apply]
    rfl
  rw [he,map_sum]
  rfl

/-- The homogeneous Dirichlet H² domain, represented by completing
smooth zero-boundary tests in all derivatives through order two.
The operator is minus the trace of the resulting Hessian. -/
def StrongGraph (F : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H) : Set (H × H) :=
  H2Data.graph '' (closure (Set.range (DirichletTest.data F)))

theorem DirichletTest.in_graph (f : DirichletTest R) :
    (F (R.clip f.value f.value_cont),-F (R.clip f.laplace f.laplace_cont)) ∈ StrongGraph F :=
  ⟨f.data F,subset_closure ⟨f,rfl⟩,f.graph⟩

theorem strong_subset : StrongGraph F ⊆ closure (Set.range (fun f : DirichletTest R =>
    (F (R.clip f.value f.value_cont),-F (R.clip f.laplace f.laplace_cont)))) := by
  rintro _ ⟨p,hp,rfl⟩
  have hm : MapsTo H2Data.graph (Set.range (DirichletTest.data F))
      (Set.range (fun f : DirichletTest R =>
        (F (R.clip f.value f.value_cont),-F (R.clip f.laplace f.laplace_cont)))) := by
    rintro _ ⟨f,rfl⟩
    exact ⟨f,f.graph.symm⟩
  exact hm.closure H2Data.continuous_graph hp

#print axioms strong_subset

end NonLocalLib.Application.H7Continue
