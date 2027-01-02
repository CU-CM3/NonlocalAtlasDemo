module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasCancellation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · The masked profile has no bias in its three empirical moments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {f : Vec d → ℝ} {b B h δ : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ}

theorem mask_abs (S : Set (Vec d)) (x : Vec d) : |mask S x| ≤ 1 := by
  unfold mask; split <;> norm_num

def chart (H : Patch f S b h) (hh : 0 < h) (R : Radial η B) (o : Fin d) :
    Chart (profile R o) (law f) h where
  D := delta h
  w := importance η h f S
  f := mask S
  g := fun _ _ => 0
  ρ := fun x _ => mask S x
  B := B/b
  F := 1
  positive := div_pos R.pos H.pos
  pos := zero_lt_one
  measD := by unfold Function.uncurry delta; fun_prop
  measW := measurable_importance H R
  bound := importance_bound H hh R
  supp := by
    intro x y hw i
    have ht : ‖delta h x y‖ < 2 := by
      by_contra! he
      simp [importance,R.cutoff _ he] at hw
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ht.le
  meas := fun _ => measurable_const
  base := mask_abs S
  size := fun x => ae_of_all _ fun _ => mask_abs S x
  order := by
    intro x; filter_upwards with z; simpa using hh.le
  taylor := by
    intro x; filter_upwards with z; simp [linear,sq_nonneg]
  law := fun x q _ _ => cancellation H hh R x q

theorem exact_mass (H : Patch f S b h) (hh : 0 < h) (R : Radial η B) (o : Fin d)
    (x : Vec d) (k : Index d) :
    ∫ z, term k z * (chart H hh R o).ρ x z ∂(profile R o).κ = (chart H hh R o).limit x k := by
  rw [← ((chart H hh R o).expand x k).2]
  apply integral_congr_ae
  filter_upwards with z
  rcases k with _|⟨i,_|j⟩ <;> simp [term,Chart.expansion,chart,linear,mul_comm]

end NonLocalLib.Application.G8.Debias
