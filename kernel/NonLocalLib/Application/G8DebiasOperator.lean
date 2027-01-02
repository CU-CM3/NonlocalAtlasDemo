module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasFit
public import NonLocalLib.Application.G8DebiasCoefficient
public import NonLocalLib.Application.G8BarrierExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Recovery of the actual symmetric graph operator in (16)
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

variable {b B : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ} {n : ℕ} {z : Fin n → Vec d} {i : Fin n}

variable {F D : ℝ} {q : Fin d → ℝ}

theorem symmetric_factor (hh : 0 < h) (hγ : Multiplier x h γ g A L R)
    (hf : Multiplier x h f q F F D) :
    Multiplier x h (factorAt x γ f) (direction (γ x) (f x) g q)
      (A*F) (firstBound A L F) (productError A L R F D h) := by
  obtain ⟨ha,hl,hr⟩ := hγ.pos
  obtain ⟨hf',_,hd⟩ := hf.pos
  constructor
  · unfold firstBound productError
    exact ⟨by positivity,by positivity,by positivity⟩
  · rw [factorAt,add_self_div_two,abs_mul]
    exact mul_le_mul hγ.val hf.val (abs_nonneg _) ha
  · exact fun i => direction_bound hγ.val hf.val (hγ.grad i) (hf.grad i)
  · intro y hy
    rw [direction_eval]
    exact direction_bound hγ.val hf.val (hγ.first y hy) (hf.first y hy)
  exact fun _ hy => step_error hh hγ hf hy

def graph (z : Fin n → Vec d) (η : ℝ → ℝ) (h : ℝ) (γ φ : Vec d → ℝ) (x : Vec d) :=
  ∑ j, Barrier.coeffAt n d η h γ x (z j) * (φ (z j)-φ x)

theorem identity (H : Patch f S b h) (hh : 0 < h) (hη : Radial η B) (o : Fin d)
    (hx : z i ∈ S) (γ φ : Vec d → ℝ) :
    NonLocalLib.Application.G7Tests.laplacian (chart H hh hη o) z i
      (product (factorAt (z i) γ f) φ (z i)) = graph z η h γ φ (z i) := by
  rw [NonLocalLib.Application.G7Tests.laplacian,Finset.sum_div,graph]
  refine Finset.sum_congr rfl fun j _ => ?_
  change importance η h f S (z i) (z j)*_/_ = _
  rw [importance,ite_eq_left hx,product,product,sub_self,mul_zero,sub_zero,
    Barrier.coeffAt,← norm_delta hh,factorAt]
  by_cases he : η ‖delta h (z i) (z j)‖ = 0
  · simp [he]
  have hp := lt_of_lt_of_le H.pos (active H hh hη hx he).2
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i
  field_simp

end NonLocalLib.Application.G8.Debias
