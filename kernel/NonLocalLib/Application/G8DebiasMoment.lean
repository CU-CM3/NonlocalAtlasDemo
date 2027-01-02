module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasChart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · A single event with accuracy δh for all three moment orders
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {f : Vec d → ℝ} {b B h δ : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ}

def miss (n d : ℕ) (h δ : ℝ) :=
  (Fintype.card (Index d):ℝ) * (n * (2*Real.exp (2-n*h^d*(δ*h)^2)))

def factor (m B b : ℝ) := (m*1/(B/b)+1)*(4*(B/b))

theorem factor_pos (R : Radial η B) (o : Fin d) (hb : 0 < b) :
    0 < factor (profile R o).mass B b := by
  have hn : 0 ≤ (profile R o).mass := measureReal_nonneg
  have hp := R.pos
  unfold factor
  positivity

theorem moments [IsProbabilityMeasure (law f)] (H : Patch f S b h)
    (hh : 0 < h) (R : Radial η B) (o : Fin d) (hδ : 0 < δ) (hd : δ*h ≤ 1) (n : ℕ) :
    let A := chart H hh R o
    ∃ U : Set (Fin (n+1) → Vec d), MeasurableSet U ∧
      1 - miss (n+1) d h δ ≤ (G7Sampling.sample (law f) (n+1)).real U ∧
      ∀ z ∈ U, ∀ i k, |A.empirical z i k-A.limit (z i) k| ≤
        factor (profile R o).mass B b * (δ*h) := by
  intro A
  have hb := A.positive
  have hf := A.pos
  have hm : 0 ≤ (profile R o).mass := measureReal_nonneg
  have hQ : 0 ≤ A.Q := by unfold Chart.Q; positivity
  obtain ⟨U,hm',hs,hS⟩ := G7Sampling.concentration A.score A.score_meas
    (fun k x y => (A.score_bound k x y).trans (mul_le_mul_of_nonneg_left
      (A.bound x y).2 (by norm_num))) (mul_pos hδ hh) hd (by positivity)
    (by positivity) hQ (A.variance hh) n
  refine ⟨U,hm',by simpa only [miss,Nat.cast_add,Nat.cast_one] using hs,fun z hz i k => ?_⟩
  have he := hS z hz i k
  rw [G7Sampling.deviation,A.score_eq,Nat.cast_add,Nat.cast_one] at he
  rw [Chart.empirical,← exact_mass H hh R o,Nat.cast_add,Nat.cast_one,div_sub' (by positivity),abs_div,
    abs_of_pos (show 0 < ((n:ℝ)+1)*h^d by positivity),div_le_iff₀ (by positivity)]
  change _ ≤ (A.Q+1)*(4*A.B)*(δ*h)*(((n:ℝ)+1)*h^d)
  dsimp only [A] at he ⊢
  convert he using 1 <;> ring_nf

end NonLocalLib.Application.G8.Debias
