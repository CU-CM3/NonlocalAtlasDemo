module

public import NonLocalLib.Application.I6FifthSimplicial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual continuous Dirichlet piecewise affine space over the mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
open scoped Classical
namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)


def polynomial (f : Plane d → ℝ) := ∀ i, ∃ (r : ℝ) (g : Plane d),
  EqOn f (linearEval r g) (piece R.board i)

/-- Representatives are ordinary continuous functions, zero on the
exterior faces and affine on each closed cell. -/
def space : Submodule ℝ (Lp ℝ 2 (baseVol R.board)) where
  carrier := {x | ∃ f : Plane d → ℝ, Continuous f ∧
    (∀ y ∈ frontier (body R.board), f y = 0) ∧ R.polynomial f ∧
    ∀ᵐ z ∂baseVol R.board, x z = f z}
  zero_mem' := by
    refine ⟨fun _ => 0,continuous_const,fun _ _ => rfl,?_,Lp.coeFn_zero _ _ _⟩
    intro i
    exact ⟨0,0,fun _ _ => by simp [linearEval]⟩
  add_mem' := by
    rintro x y ⟨f,hf,hb,hp,hx⟩ ⟨g,hg,hc,hq,hy⟩
    refine ⟨fun z => f z+g z,hf.add hg,fun z hz => by simp only [hb z hz,hc z hz,add_zero],?_,?_⟩
    · intro i
      obtain ⟨r,u,h⟩ := hp i
      obtain ⟨s,w,h'⟩ := hq i
      refine ⟨r+s,u+w,fun z hz => ?_⟩
      simp only [h hz,h' hz,linearEval,inner_add_left]
      ring
    filter_upwards [hx,hy,Lp.coeFn_add x y] with z hf' hg' he
    rw [he,Pi.add_apply,hf',hg']
  smul_mem' := by
    rintro a x ⟨f,hf,hb,hp,hx⟩
    refine ⟨fun z => a*f z,continuous_const.mul hf,
      fun z hz => by simp only [hb z hz,mul_zero],?_,?_⟩
    · intro i
      obtain ⟨r,u,h⟩ := hp i
      refine ⟨a*r,a • u,fun z hz => ?_⟩
      simp only [h hz,linearEval,real_inner_smul_left,mul_add]
    filter_upwards [hx,Lp.coeFn_smul a x] with z hf' he
    rw [he,Pi.smul_apply,hf',smul_eq_mul]

#print axioms space

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
