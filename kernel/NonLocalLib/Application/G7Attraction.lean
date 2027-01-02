module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Spread
public import NonLocalLib.Kernel.WindowPin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · A deterministic error estimate around one half
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open Window

variable {n : ℕ} (z : Fin n → UnitAddCircle) {h : ℝ} {u : Vert n → ℝ}

def charge (h : ℝ) (b : Bool) := ∑ i, link h (loc b) (z i)

def even (h : ℝ) : Prop :=
  (n:ℝ)*h/8 ≤ charge z h false ∧ (n:ℝ)*h/8 ≤ charge z h true ∧
    |charge z h false - charge z h true| ≤ n*h^2/16

theorem paired (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h)
    (hd : even z h) (hu : equation z h u) (i : Fin n) :
    |free u i-1/2| ≤ 2*spread n h+h := by
  obtain ⟨ha,hb,hc⟩ := hd
  have hsum : 0 < charge z h false+charge z h true := by
    linarith [(show 0 < (n:ℝ)*h by positivity)]
  have hd' : |charge z h false-charge z h true| ≤ (charge z h false+charge z h true)*h := by
    refine hc.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add ha hb) hh.le,
      show 0 ≤ n*h^2 by positivity]
  have he := total _ (free u) (symmetric z h)
  unfold out conduct at he
  simp_rw [balance z hh hu] at he
  have hmi := Window.common (fun j => link h (loc false) (z j)) (fun j => link h (loc true) (z j))
    (fun _ => (link_bounds hh _ _).1) (fun _ => (link_bounds hh _ _).1) he
    (spread_bound z hn hh ht hp hu)
  have hb' := Window.center hsum hd' hmi
  exact (abs_sub_le _ (mean z h u 0) _).trans (by linarith [spread_bound z hn hh ht hp hu i])

def error (n : ℕ) (h : ℝ) := 768/√(n*h^4)+h

theorem rate (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) :
    2*spread n h+h ≤ error n h := by
  obtain ⟨_,_,hk⟩ := mesh hh ht
  unfold spread cost error
  rw [Real.sqrt_mul (Nat.cast_nonneg _),show h^4=(h^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg h)]
  apply add_le_add_left
  field_simp
  nlinarith

theorem attraction (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h)
    (hd : even z h) (hu : equation z h u) (i : Fin n) :
    |free u i-1/2| ≤ error n h := (paired z hn hh ht hp hd hu i).trans (rate hn hh ht)

end NonLocalLib.Application.G7.Endpoint
