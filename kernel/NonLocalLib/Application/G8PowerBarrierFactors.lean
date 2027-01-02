module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a fixed density bound and a rescaled singular coefficient
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

variable {A F D : ℝ} {f : Vec d → ℝ}

def weighted (o : Vec d) (p r α : ℝ) (y : Vec d) := (r/p)^α + power o r (-α) y

theorem central (hx : dist x o = r) (hr : 0 < r) :
    weighted o p r α x = 1+(r/p)^α := by
  rw [weighted,power,hx,div_self hr.ne',Real.one_rpow,add_comm]

theorem multiplier (hb : Budget (-α) A) (ha : 0 ≤ α)
    (hx : dist x o = r) (hr : 0 < r) (hp : r ≤ p)
    (hh : 0 < h) (hs : h/r ≤ 1/16) :
    Debias.Multiplier x h (weighted o p r α) (slope (axis o x r) r (-α)) 2
      (A/r) (h*(A/r^2)) := by
  have ht := controlled hb hx hr hh hs
  have hA := hb.pos
  have hp' := hr.trans_le hp
  refine ⟨⟨by norm_num,by positivity,by positivity⟩,?_,ht.grad,?_,?_⟩
  · rw [central hx hr,abs_of_nonneg (by positivity)]
    linarith [Real.rpow_le_one (by positivity : 0 ≤ r/p) ((div_le_one hp').mpr hp) ha]
  · intro y hy
    rw [lin,abs_div,abs_mul,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [hb.lower,abs_nonneg (-α*(-α-2)),mul_le_mul_of_nonneg_left
      (inner_bound (unit hx hr) (neighbor hh hy)) (abs_nonneg (-α))]
  · intro y hy
    rw [weighted,weighted,add_sub_add_left_eq_sub]
    convert ht.second y hy using 1
    ring

theorem density {b : ℝ} (hb : 0 ≤ b) (hx : f x ∈ Icc b F) (hD : 0 ≤ D)
    (hl : ∀ y, dist y x < 2*h → |f y-f x| ≤ D*h) :
    Debias.Multiplier x h f (fun _ => 0) F F D := by
  have hf := hb.trans hx.1
  have hf' := hf.trans hx.2
  refine ⟨⟨hf',hf',hD⟩,by rw [abs_of_nonneg hf]; exact hx.2,
    fun _ => by simpa using hf',?_,?_⟩
  · intro y _
    simpa [linear] using hf'
  · intro y hy
    simpa [linear] using hl y hy

end NonLocalLib.Application.G8.PowerBarrier
