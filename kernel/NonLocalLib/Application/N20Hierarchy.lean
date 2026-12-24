module

public import NonLocalLib.Application.N20Overlap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From a telescoping hierarchy to the lexicographic XZ infimum. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m j : ℕ} {B : Fin m → Block E} {r : E} {c D A L : ℝ}
  {l : List (Block E)}

lemma extend (x : Fin m → E) (hx : ∀ i, x i ∈ (B i).val)
    (h : Cost l r c) :
    Cost (List.ofFn B ++ l) ((∑ i, x i)+r) (squares (corrections B x r) + c) := by
  induction m with
  | zero => simpa [squares] using h
  | succ m ih =>
    let y := fun i : Fin m => x i.succ
    let a := fun i : Fin m => B i.succ
    have z : later x 0 = ∑ i, y i := by
      simp [later,Fin.sum_univ_succ,y]
    have s (i : Fin m) : later x i.succ = later y i := by
      simp [later,Fin.sum_univ_succ,y]
    rw [List.ofFn_succ,List.cons_append,Fin.sum_univ_succ,squares,Fin.sum_univ_succ]
    refine ⟨x 0,hx 0,(∑ i, y i)+r,squares (corrections a y r)+c,
      (add_assoc _ _ _).symm,ih y (fun i => hx i.succ),?_⟩
    simp only [corrections,z,s,squares,a,add_assoc]

/-- L controls the interpolation residual. A controls the sum of
squared local energies of a level difference, before taking any
ordered tail or projection. -/
inductive Levels (D L A : ℝ) : (E →L[ℝ] E) → List (Block E) → ℕ → Prop
  | done : Levels D L A 1 [] 0
  | push {m j : ℕ} {B : Fin m → Block E} {l : List (Block E)} {R T : E →L[ℝ] E}
      (O : Overlap B D)
      (localData : ∀ v, ‖v-T v‖ ≤ L*‖v‖ ∧ ∃ x : Fin m → E,
        (∀ i, x i ∈ (B i).val) ∧ ∑ i, x i = T v - R v ∧ squares x ≤ A*‖v‖^2)
      (tail : Levels D L A T l j) :
      Levels D L A R (List.ofFn B ++ l) (j+1)

def costFactor (D L A : ℝ) := 2*D*L^2 + 2*D^2*A

lemma telescoping {R : E →L[ℝ] E} (ok : Levels D L A R l j)
    (hD : 1 ≤ D) (v : E) :
    ∃ c, Cost l (v-R v) c ∧ c ≤ j * costFactor D L A * ‖v‖^2 := by
  induction ok with
  | done => exact ⟨0,⟨sub_self _,rfl⟩,by simp⟩
  | @push m j B l R T O data tail ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨r,x,hx,eq,en⟩ := data v
    have g := extend x hx ht
    rw [eq, show T v - R v + (v - T v) = v - R v by abel] at g
    refine ⟨_,g,?_⟩
    have p : 0 < D := by linarith
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) r 2) (by positivity : 0 ≤ 2*D)
    have h₂ := mul_le_mul_of_nonneg_left en (by positivity : 0 ≤ 2*D^2)
    have step := (rowCost O hD x hx (v-T v)).trans (add_le_add h₁ h₂)
    rw [Nat.cast_add,Nat.cast_one]
    apply (add_le_add step h).trans_eq
    unfold costFactor
    ring

end NonLocalLib.Application.N20.XZ
