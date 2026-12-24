module

public import NonLocalLib.Application.N19Energy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complement of (4.8) is the cubic 3r²−2r³ in a clamped
coordinate. Its slope is 6r(1−r) times the slope of that coordinate. -/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Extension
open NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Y k B d ε : ℝ}

def cubic (Y y : ℝ) := 3*(tail Y y)^2 - 2*(tail Y y)^3
def dslope (Y y : ℝ) := 6 * tail Y y * (1-tail Y y) * slope Y y

lemma boundCubic (hy : 2 ≤ Y) (t : ℝ) :
    |cubic Y t| ≤ 1 ∧ |dslope Y t| ≤ 2 := by
  have a : 0 ≤ tail Y t := le_min zero_le_one (le_max_left _ _)
  have c : tail Y t ≤ 1 := min_le_left _ _
  have j : 0 ≤ 1-tail Y t := sub_nonneg.mpr c
  have p : 0 ≤ 6 * tail Y t * (1-tail Y t) := by positivity
  have q : 6 * tail Y t * (1-tail Y t) ≤ 2 := by
    linarith only [sq_nonneg (1 - 2*tail Y t)]
  have d : |slope Y t| ≤ 1 := by
    have pos : 0 < Y := by linarith
    rw [NonLocalLib.Application.N10.Cylinder.slope]
    split
    · rw [abs_of_pos (by positivity)]
      exact (div_le_one pos).mpr hy
    · norm_num
  constructor
  · rw [cubic,abs_le]
    constructor
    · linarith only [mul_nonneg (sq_nonneg (tail Y t)) (show 0 ≤ 3-2*tail Y t by linarith)]
    · linarith only [mul_nonneg (sq_nonneg (1-tail Y t))
        (show 0 ≤ 1+2*tail Y t by positivity)]
  · rw [dslope,abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_right p d).trans q

lemma smooth (hy : 2 ≤ Y) : Admissible Y (cubic Y) (dslope Y) where
  cont := by unfold cubic tail; fun_prop
  deriv t a h := by
    have g := (piecewise (by linarith : 1 ≤ Y)).deriv t a h
    have q := ((g.pow 2).const_mul 3).sub ((g.pow 3).const_mul 2)
    unfold cubic dslope
    convert q using 1
    norm_num
    ring
  bound := ⟨2,fun z => ⟨(boundCubic hy z).1.trans (by norm_num),(boundCubic hy z).2⟩⟩

def trimmed (S : Slices E X H G μ Y k) (u : E) := u - S.multiply (cubic Y) u
def pref (k : ℝ) := √(2*(2+8/k^2))

lemma trim (hk : 0 < k) (hy : 2 ≤ Y) (S : Slices E X H G μ Y k)
    (g : G →L[ℝ] ℝ) (u : E) (full : ∀ w, ⟪u,w⟫ = g (S.tr w)) :
    trimmed S u ∈ S.M ∧
    ‖u-trimmed S u‖ ≤ pref k * exp (-k*Y/4) * (‖g‖ * ‖S.tr‖) := by
  have t : 1 ≤ Y := by linarith
  refine ⟨S.top (smooth hy) (fun z hz => by rw [cubic,tail_high t hz]; norm_num) u,?_⟩
  let v := trimmed S u
  let d := S.multiply (cubic Y) u
  obtain ⟨a,b,c⟩ := S.exponential_test hk t u g full
  have he : ∀ᵐ z ∂μ, 0 ≤ S.energy u z :=
    Filter.Eventually.of_forall fun z => by unfold Slices.energy; positivity
  have cost : ‖u-v‖^2 = ∫ z, S.energy d z ∂μ := by
    rw [show u-v = d from sub_sub_cancel _ _,S.normSq]
  have cut : ∀ᵐ z ∂μ, (z < Y/2 → S.energy d z = 0) ∧
      S.energy d z ≤ (2+8/k^2) * S.energy u z := by
    filter_upwards [S.gap u,S.product (smooth hy) u] with z h hp
    simp only [d,Slices.energy,hp.1,hp.2]
    constructor
    · intro e
      simp [cubic,dslope,tail_low t e.le]
    · exact cutoff_cost hk (boundCubic hy z).1 (boundCubic hy z).2 _ _ _ h
  exact quarter hk (B := 2 + 8 / k^2) (by positivity) (by positivity)
    u v v (by simp) (S.integrable u) (S.integrable d) he a b (S.crossing hk u) c
    (S.apriori u g full) cost cut

end NonLocalLib.Application.N19.Extension
