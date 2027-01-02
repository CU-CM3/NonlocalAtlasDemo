module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Product of the density with a symmetrized weight
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {g p : Fin d → ℝ} {Q : Fin d → Fin d → ℝ} {A L R T J U : ℝ}

variable {F D ω : ℝ} {q : Fin d → ℝ}

def factorAt (x : Vec d) (γ f : Vec d → ℝ) (y : Vec d) := (γ x+γ y)/2 * f y

def direction (a b : ℝ) (g q : Fin d → ℝ) (k : Fin d) := a*q k + b/2*g k

def firstBound (A L F : ℝ) := A*F+F/2*L

def productError (A L R F D h : ℝ) := A*D+F/2*R+(L+R)*(F+D)/2*h

theorem direction_eval (a b : ℝ) (g q : Fin d → ℝ) (z : Vec d) :
    linear (direction a b g q) z = a*linear q z + b/2*linear g z := by
  simp [linear,direction,Finset.sum_add_distrib,Finset.mul_sum,add_mul,mul_assoc]

theorem direction_bound {a b r s : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ F) (hr : |r| ≤ L) (hs : |s| ≤ F) :
    |a*s+b/2*r| ≤ firstBound A L F := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hf := (abs_nonneg _).trans hb
  exact add_le_add (mul_le_mul ha hs (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul (div_le_div_of_nonneg_right hb (by norm_num)) hr (abs_nonneg _) (by positivity))

theorem change_bound (hh : 0 < h) (hv : Multiplier x h v g A L R)
    {y : Vec d} (hy : dist y x < 2*h) : |v y-v x| ≤ (L+R)*h := by
  have he := abs_add_le (v y-v x-h*linear g (delta h x y)) (h*linear g (delta h x y))
  rw [sub_add_cancel,abs_mul,abs_of_pos hh] at he
  linarith [hv.approx y hy,mul_le_mul_of_nonneg_left (hv.first y hy) hh.le]

theorem step_error (hh : 0 < h) (hγ : Multiplier x h γ g A L R)
    (hf : Multiplier x h f q F F D) {y : Vec d} (hy : dist y x < 2*h) :
    |factorAt x γ f y-factorAt x γ f x-h*linear (direction (γ x) (f x) g q) (delta h x y)| ≤
      productError A L R F D h*h := by
  have ha := mul_le_mul hγ.val (hf.approx y hy) (abs_nonneg _) hγ.pos.1
  have hb := mul_le_mul hf.val (hγ.approx y hy) (abs_nonneg _) hf.pos.1
  have hc := mul_le_mul (change_bound hh hγ hy) (change_bound hh hf hy) (abs_nonneg _)
    (mul_nonneg (add_nonneg hγ.pos.2.1 hγ.pos.2.2) hh.le)
  rw [← abs_mul] at ha hb hc
  rw [factorAt,factorAt,direction_eval]
  unfold productError
  obtain ⟨ha,hb'⟩ := abs_le.mp ha
  obtain ⟨hc',hd⟩ := abs_le.mp hb
  obtain ⟨he,hf'⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end NonLocalLib.Application.G8.Debias
