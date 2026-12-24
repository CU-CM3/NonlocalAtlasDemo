module

public import NonLocalLib.Application.N20Hierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit operator bound for the symmetric forward-backward cycle. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {j : ℕ} {D A L : ℝ} {l : List (Block E)}

lemma covered {v : E} {t : ℝ} (h : Cost l v t) : v ∈ total l := by
  induction l generalizing v t with
  | nil => exact h.1
  | cons a l ih =>
    obtain ⟨y,hy,z,c,rfl,hz,_⟩ := h
    exact Submodule.mem_sup.mpr ⟨_,hy,_,ih hz,rfl⟩

lemma levelBound (ok : Levels D L A 0 l j)
    (hD : 1 ≤ D) (v : E) (hv : ‖v‖ = 1) :
    minimal l v ≤ j * costFactor D L A := by
  obtain ⟨c,h,hc⟩ := telescoping ok hD v
  rw [zero_apply,sub_zero] at h
  rw [hv,one_pow,mul_one] at hc
  have lo : BddBelow {s | Cost l v s} := ⟨0,fun _ p => nonnegative p⟩
  exact (csInf_le lo (show c ∈ {s | Cost l v s} from h)).trans hc

variable [CompleteSpace E]

def cycle (l : List (Block E)) := adjoint (product l) ∘L product l

theorem multilevel [Nontrivial E] (ok : Levels D L A 0 l j)
    (hD : 1 ≤ D) :
    ‖cycle l‖ ≤ 1 - 1/(1 + j * costFactor D L A) := by
  have span : total l = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨c,h,_⟩ := telescoping ok hD v
    rw [zero_apply,sub_zero] at h
    exact covered h
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hu]
  let S := {r | ∃ x : E, ‖x‖ = 1 ∧ minimal l x = r}
  have ne : S.Nonempty := ⟨_,v,hv,rfl⟩
  have up : ↑j * costFactor D L A ∈ upperBounds S := by
    rintro _ ⟨x,hx,rfl⟩
    exact levelBound ok hD x hx
  have hi : c₀ l ≤ ↑j * costFactor D L A := csSup_le ne up
  have p : 0 ≤ c₀ l :=
    (nonnegative (optimal l span v).1).trans
      (le_csSup (show BddAbove S from ⟨_,up⟩) ⟨v,hv,rfl⟩)
  rw [cycle,norm_adjoint_comp_self,← sq,identity l span]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (add_le_add_right hi _)) _

end NonLocalLib.Application.N20.XZ
