module

public import NonLocalLib.Application.N20Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilevel analysis in the weighted energy inner product

The map J measures weighted L² mass. E carries the energy product.
Z is the squared vertical derivative norm for line relaxation and
vanishes for point relaxation. The horizontal mesh size h is positive;
the maximal vertical step d is bounded by G h. All constants in the
estimates are common to the levels. The previous level starts at
zero and the final interpolation is the identity.
-/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : E →L[ℝ] H} {Z : E → ℝ} {m j : ℕ}
    {D S C I A G V h d : ℝ} {l : List (Block E)}
    {B : Fin m → Block E} {R T : E →L[ℝ] E}

structure Constants (D S C I A G V : ℝ) : Prop where
  degree : 1 ≤ D
  stable : 0 ≤ S
  approx : 0 ≤ C
  inverse : 0 ≤ I
  mass : 0 ≤ A
  aspect : 0 ≤ G
  vertical : 0 ≤ V

structure Estimates (J : E →L[ℝ] H) (Z : E → ℝ) (S C I A V h d : ℝ)
    (B : Fin m → Block E) (R T : E →L[ℝ] E) : Prop where
  stable : ∀ v, ‖T v‖ ≤ S*‖v‖
  previous : ∀ v, ‖R v‖ ≤ S*‖v‖
  approx : ∀ v, ‖J (v-T v)‖ ≤ C*(h+d)*‖v‖
  coarse : ∀ v, ‖J (v-R v)‖ ≤ 2*C*(h+d)*‖v‖
  inverse : ∀ i, ∀ w ∈ (B i).val, ‖w‖^2 ≤ I/h^2 * ‖J w‖^2 + Z w
  components : ∀ v, ∃ x : Fin m → E,
    (∀ i, x i ∈ (B i).val) ∧ ∑ i, x i = T v - R v ∧
    (∑ i, ‖J (x i)‖^2) ≤ A*‖J (T v - R v)‖^2 ∧
    (∑ i, Z (x i)) ≤ V*‖T v - R v‖^2

inductive Grid (J : E →L[ℝ] H) (Z : E → ℝ) (D S C I A G V : ℝ) :
    (E →L[ℝ] E) → List (Block E) → ℕ → Prop
  | done : Grid J Z D S C I A G V 1 [] 0
  | push {m j : ℕ} {B : Fin m → Block E} {l : List (Block E)}
      {R T : E →L[ℝ] E} {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
      (aspect : d ≤ G*h) (O : Overlap B D) (localData : Estimates J Z S C I A V h d B R T)
      (tail : Grid J Z D S C I A G V T l j) :
      Grid J Z D S C I A G V R (List.ofFn B ++ l) (j+1)

def energyFactor (S C I A G V : ℝ) := I*A*(3*C*(1+G))^2 + V*(2*S)^2

lemma localEnergy (hc : Constants D S C I A G V) (hh : 0 < h)
    (aspect : d ≤ G*h) (E₀ : Estimates J Z S C I A V h d B R T) (v : E) :
    ‖v-T v‖ ≤ (1+S)*‖v‖ ∧ ∃ x : Fin m → E, (∀ i, x i ∈ (B i).val) ∧
      ∑ i, x i = T v - R v ∧ squares x ≤ energyFactor S C I A G V * ‖v‖^2 := by
  obtain ⟨deg,st,ca,inv,ma,ga,ve⟩ := hc
  obtain ⟨x,hx,ex,h₁,h₂⟩ := E₀.components v
  refine ⟨(norm_sub_le _ _).trans ((add_le_add le_rfl (E₀.stable v)).trans_eq (by ring)),
    x,hx,ex,?_⟩
  have e : ‖T v-R v‖ ≤ 2*S*‖v‖ :=
    (norm_sub_le _ _).trans ((add_le_add (E₀.stable v) (E₀.previous v)).trans_eq (by ring))
  have f : ‖J (T v-R v)‖ ≤ 3*C*(1+G)*h*‖v‖ := by
    rw [show J (T v-R v) = J (v-R v) - J (v-T v) by
      rw [← map_sub]; congr 1; abel]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (E₀.coarse v) (E₀.approx v)).trans
    linarith only [mul_le_mul_of_nonneg_right aspect (by positivity : 0 ≤ C*‖v‖)]
  have p := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) f 2) ma)
  have q := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e 2) ve)
  unfold squares
  apply (Finset.sum_le_sum (fun i _ => E₀.inverse i (x i) (hx i))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ I/h^2)) q).trans_eq
  unfold energyFactor
  field_simp

lemma convertGrid (hc : Constants D S C I A G V) (M : Grid J Z D S C I A G V R l j) :
    Levels D (1+S) (energyFactor S C I A G V) R l j := by
  induction M with
  | done => exact .done
  | push hh hd aspect O data tail ih => exact .push O (localEnergy hc hh aspect data) ih

end NonLocalLib.Application.N20.XZ
