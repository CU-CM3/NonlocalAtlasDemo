module

public import NonLocalLib.Kernel.AlternatingCube
public import NonLocalLib.Application.I6OrderedSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Alternating eigenfunctions on the ordered simplex

Permutation of the sine frequencies preserves the common eigenvalue. Pairwise cancellation imposes the zero trace on every sloping facet.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes.Chamber
open SineSpan
variable {E : Axes d} (S : E.Chamber T)

def encode {x : Plane d} (hx : x ∈ body T) : Cube (Fin d) :=
  ⟨fun i => E.angle i x,fun i => ((S.constraints hx).1 i).1,
    fun i => ((S.constraints hx).1 i).2⟩

def alternant (E : Axes d) (k : Fin d → ℤ) (x : Plane d) :=
  ∑ s : Equiv.Perm (Fin d), weight s * E.atom (k ∘ s.symm) x

theorem cont (E : Axes d) (k : Fin d → ℤ) : Continuous (alternant E k) :=
  continuous_finsetSum _ fun s _ => continuous_const.mul (E.atom_cont (k ∘ s.symm))

theorem encode_wave (k : Fin d → ℤ) {x : Plane d} (hx : x ∈ body T) :
    alternant E k x = alt (SineSpan.wave proj k) (S.encode hx) := by
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun r => weight s * r)
  change (∏ i, Real.sin ((k (s.symm i):ℝ) * E.angle i x)) =
    ∏ i, Real.sin ((k i:ℝ) * E.angle (s i) x)
  rw [← Equiv.prod_comp s (fun i => Real.sin ((k (s.symm i):ℝ) * E.angle i x))]
  simp

include S in
theorem zero_faces (k : Fin d → ℤ) {x} (hx : x ∈ frontier (body T)) :
    alternant E k x = 0 := by
  rcases S.boundary hx with ⟨i,h⟩|⟨i,j,h,e⟩
  · exact Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (E.atom_edge _ _ x h)
  have ht : x ∈ body T := (compact_body T).isClosed.closure_eq ▸ hx.1
  rw [S.encode_wave k ht]
  exact SineSpan.cancel h e _

include S in
theorem same_rate (k : Fin d → ℤ) (s : Equiv.Perm (Fin d)) :
    E.eigen (k ∘ s.symm) = E.eigen k := by
  rw [eigen,eigen]
  rw [← Equiv.sum_comp s (fun i => ((k ∘ s.symm) i * E.freq i)^2)]
  exact Finset.sum_congr rfl fun i _ => by simp [S.common (s i) i]

include S in
theorem eigenfunction (k : Fin d → ℤ) :
    ∃ f : Field d, f.u = alternant E k ∧ ∀ x, lap f x = -E.eigen k * f.u x := by
  have he (R : Finset (Equiv.Perm (Fin d))) :
      ∃ f : Field d, (∀ x, f.u x = ∑ s ∈ R, weight s * E.atom (k ∘ s.symm) x) ∧
        ∀ x, lap f x = -E.eigen k * f.u x := by
    induction R using Finset.induction_on with
    | empty =>
      exact ⟨blank d,by simp [blank],by simp [blank,lap,curvature]⟩
    | @insert s R hs ih =>
      obtain ⟨f,hf,ht⟩ := ih
      obtain ⟨g,hg,hh⟩ := E.diagonal (k ∘ s.symm)
      refine ⟨plus (times (weight s) g) f,fun x => ?_,fun x => ?_⟩
      · change weight s * g.u x + f.u x = _
        rw [Finset.sum_insert hs,hg,hf]
      have h₀ : lap (plus (times (weight s) g) f) x = weight s * lap g x + lap f x := by
        rw [lap,lap,lap,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change ⟪frame d i,weight s • g.Hess x (frame d i) + f.Hess x (frame d i)⟫ = _
        rw [inner_add_right,real_inner_smul_right]
        rfl
      rw [h₀,ht,hh,S.same_rate]
      change _ = -E.eigen k * (weight s*g.u x+f.u x)
      ring
  obtain ⟨f,hf,hg⟩ := he Finset.univ
  exact ⟨f,funext hf,hg⟩

#print axioms zero_faces
#print axioms eigenfunction

end Axes.Chamber

end NonLocalLib.Application.I6.Graded.Fifth
