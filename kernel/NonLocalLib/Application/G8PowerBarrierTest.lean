module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierMatrices
public import NonLocalLib.Application.G8PowerBarrierRemainders
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · scale dependent tests on the annulus
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

variable {C : ℝ}

theorem component {a : Vec d} (ha : ‖a‖ = 1) (i : Fin d) : |a i| ≤ 1 := by
  simpa [Real.norm_eq_abs,ha] using PiLp.norm_apply_le a i

theorem inner_bound {a z : Vec d} (ha : ‖a‖ = 1) (hz : ‖z‖ ≤ 2) : |⟪a,z⟫| ≤ 2 := by
  simpa [ha] using (abs_real_inner_le_norm a z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

theorem controlled (hb : Budget β C) (hx : dist x o = r) (hr : 0 < r) (hh : 0 < h)
    (hs : h/r ≤ 1/16) :
    let a := axis o x r
    Debias.Test x h (power o r β) (slope a r β) (shape a r β) (C/r) (C/r^2) (C/r^3) := by
  intro a
  have ha : ‖a‖ = 1 := unit hx hr
  have hC := hb.pos
  have key (y : Vec d) (hy : dist y x < 2*h) :
      let z := Debias.delta h x y
      let v := power o r β y - power o r β x
      |v| ≤ C/r*h ∧ |v-h*linear (slope a r β) z| ≤ C/r^2*h^2 ∧
      |v-h*linear (slope a r β) z-h^2/2*G7Tests.quad (shape a r β) z| ≤ C/r^3*h^3 := by
    intro z
    have hz : ‖z‖ ≤ 2 := neighbor hh hy
    have hz' : |‖z‖^2| ≤ 4 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg z]
    have he := hb.bounds _ _ _ (inner_bound ha hz) hz' (div_pos hh hr) hs
    have hp : power o r β x = 1 := by rw [power,hx,div_self hr.ne',Real.one_rpow]
    dsimp only
    rw [hp,expand hx hr hh,lin,qq]
    dsimp only [z,a] at he ⊢
    ring_nf at he ⊢
    exact he
  refine ⟨⟨by positivity,by positivity,by positivity⟩,?_,?_,
    fun y hy => (key y hy).1,fun y hy => (key y hy).2.1,fun y hy => (key y hy).2.2⟩
  · intro i
    rw [slope,abs_div,abs_mul,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [hb.lower,mul_le_mul_of_nonneg_left (component ha i) (abs_nonneg β),
      abs_nonneg β,abs_nonneg (β*(β-2))]
  · intro i j
    rw [shape,abs_div,abs_of_nonneg (sq_nonneg r)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg r)
    apply (abs_add_le _ _).trans
    have he : |if i=j then β else 0| ≤ |β| := by split <;> simp
    rw [abs_mul _ (a j),abs_mul _ (a i)]
    have h1 := mul_le_mul_of_nonneg_left (component ha i) (abs_nonneg (β*(β-2)))
    have h2 := mul_le_mul_of_nonneg_left (component ha j)
      (mul_nonneg (abs_nonneg (β*(β-2))) (abs_nonneg (a i)))
    linarith only [he,hb.lower,h1,h2,abs_nonneg β]

end NonLocalLib.Application.G8.PowerBarrier
