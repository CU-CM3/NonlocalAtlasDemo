module

public import NonLocalLib.Kernel.BondCompactMinimum
public import NonLocalLib.Kernel.Lifting
public import NonLocalLib.Kernel.SignedSmall
public import NonLocalLib.Kernel.ResolventSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Solvability with the spectrum tested in the displacement space
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SignedEquilibrium

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open BondMinimum Variational

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace X]

variable [CompleteSpace Z]

def LinearResult (J : X →L[ℝ] Z) (a : X → X → ℝ) (f : Z → Z → ℝ) (P : Prop) :=
  (∃ T : Z →L[ℝ] X, (∀ z v, a (T z) v = f z (J v)) ∧
    (P → IsCompactOperator (T.comp J) ∧
      ∀ t : ℝ,
        ((∃ u ≠ 0, ∀ v, a u v + t * f (J u) (J v) = 0) ↔ Resonant (J.comp T) t) ∧
        (¬Resonant (J.comp T) t →
          ∃ C : ℝ, 0 < C ∧ ∀ b : StrongDual ℝ X,
            (∃! u, ∀ v, a u v + t * f (J u) (J v) = b v) ∧
            ∀ u, (∀ v, a u v + t * f (J u) (J v) = b v) → ‖u‖ ≤ C * ‖b‖))) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ b : StrongDual ℝ X,
    ∃! u, (∀ v, a u v + t * f (J u) (J v) = b v) ∧
      ∀ y, y ≠ u → (a u u + t * f (J u) (J u)) / 2 - b u <
        (a y y + t * f (J y) (J y)) / 2 - b y)

theorem linear_result (S : X →L[ℝ] Y) (J : X →L[ℝ] Z)
    (a : X → X → ℝ) (f : Z → Z → ℝ) (P : Prop)
    (ha : ∀ u v, ⟪S u,S v⟫ = a u v)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hf : ∀ x y, f x y = f y x)
    (G : Z →L[ℝ] X →L[ℝ] ℝ) (hg : ∀ z v, G z v = f z (J v))
    (hp : P → IsCompactOperator (G.comp J)) :
    LinearResult J a f P := by
  let A : X →L[ℝ] X →L[ℝ] ℝ := (innerSL ℝ).bilinearComp S S
  let D := G.comp J
  have hA (u v) : A u v = a u v := ha u v
  have hD (u v) : D u v = f (J u) (J v) := hg _ _
  have hs (u v) : A u v = A v u := real_inner_comm _ _
  have hd (u v) : D u v = D v u := by rw [hD,hD,hf]
  have h : IsCoercive A := by
    obtain ⟨c,hc,hb⟩ := hc
    refine ⟨c,hc,fun u => ?_⟩
    rw [mul_assoc,← sq]
    exact (hb u).trans_eq (real_inner_self_eq_norm_sq _).symm
  let T := (solve A h).comp G
  have hT (z : Z) (v : X) : A (T z) v = G z v := solve_apply A h (G z) v
  have he (u v : X) : A ((T.comp J) u) v = D u v := hT _ _
  unfold LinearResult
  refine ⟨⟨T,fun z v => (hA _ _).symm.trans ((hT z v).trans (hg z v)),?_⟩,?_⟩
  · intro hP
    have hk : IsCompactOperator (T.comp J) := (hp hP).clm_comp (solve A h)
    refine ⟨hk,fun t => ?_⟩
    rw [resonance_iff J T t]
    constructor
    · simpa only [hA,hD] using parameter h he hk t
    intro ht
    simpa only [hA,hD] using regular (D:=D) h (hp hP) he hk t ht
  simpa only [hA,hD] using small h hs hd

end NonLocalLib.Kernel.SignedEquilibrium
