module

public import NonLocalLib.Application.I6GradedShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform patch multiplicity on the base mesh

The length and overlap bounds concern only the incidence graph. The same nodal values are used by all adjacent cells. At a Dirichlet node the coefficient is set to zero, with any boundary moment error tracked separately.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

structure Board (d : ℕ) (h C : ℝ) (N : ℕ) (ι σ : Type*) [Fintype ι] [DecidableEq ι] where
  positive : 0 < h
  bound : 0 ≤ C
  K : ι → Chart d h
  vertex : σ → Plane d
  boundary : σ → Prop
  S : ∀ i, Shape (K i) C vertex
  patch : ι → Finset ι
  self : ∀ i, i ∈ patch i
  overlap : ∀ j, ((Finset.univ.filter (fun i => j ∈ patch i)).card:ℝ) ≤ C
  pick : σ → Field d → ℝ
  reach : ∀ i, ∀ v ∈ (S i).nodes, ∃ n ≤ N, Route K (patch i) C (vertex v) (pick v) n i

namespace Board
variable (T : Board d h C N ι σ)


def nodes (f : Field d) (j : σ) : ℝ := by
  classical
  exact if T.boundary j then 0 else T.pick j f

theorem homogeneous (f : Field d) {j : σ} (hj : T.boundary j) : T.nodes f j = 0 := by
  classical
  simp [nodes,hj]

def mass (f : Field d) := ∑ i, (T.K i).mass f

theorem mass_nn (f : Field d) : 0 ≤ T.mass f :=
  Finset.sum_nonneg fun i _ => (T.K i).mass_nn f

theorem star_sum (f : Field d) :
    ∑ i, starMass T.K (T.patch i) f ≤ C * T.mass f := by
  have eq (i : ι) : starMass T.K (T.patch i) f =
      ∑ j, if j ∈ T.patch i then (T.K j).mass f else 0 := by
    rw [← Finset.sum_filter]
    simp [starMass]
  simp_rw [eq]
  rw [Finset.sum_comm,mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (T.overlap j) ((T.K j).mass_nn f)

def edgeSize (f : Field d) (ε : ℝ) := ∀ j, T.boundary j → (T.pick j f)^2 ≤ h^4 * ε

theorem node_bound (i : ι) {j : σ} (hj : j ∈ (T.S i).nodes)
    {f : Field d} {ε : ℝ} (he : 0 ≤ ε) (hf : T.edgeSize f ε) :
    (T.nodes f j - (T.K i).affine f (T.vertex j))^2 ≤
      2*(h^4*ε + pathFactor d C N * h^4 * starMass T.K (T.patch i) f) := by
  have h₁ : (T.nodes f j - T.pick j f)^2 ≤ h^4*ε := by
    by_cases hb : T.boundary j
    · rw [T.homogeneous f hb,zero_sub,neg_sq]
      exact hf j hb
    simp only [nodes,ite_eq_right hb,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨n,hn,L⟩ := T.reach i j hj
  have h₂ := (L.bound f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (path_mono d C hn) (by positivity : 0 ≤ h^4))
    (star_nn T.K (T.patch i) f))
  apply (sq_join _ _ (T.pick j f)).trans
  rw [sub_sq_comm ((T.K i).affine _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)

end Board

end Reference

end NonLocalLib.Application.I6.Graded
