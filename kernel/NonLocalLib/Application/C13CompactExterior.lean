module

public import NonLocalLib.Application.C13CompactRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preservation of the exterior constraint on an unbounded complement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)] [NeZero n]

variable {S D : Set (Space n)} {B : ℝ} {z : Graph n p} {Z : ℕ → Graph n p}

def fixed (Ω : Set X) (u : X → ℝ) (z : Graph n p) : Prop :=
  (z.fst : X → ℝ) =ᵐ[volume.restrict Ωᶜ] u

omit [NeZero n] [Fact (1 ≤ ENNReal.ofReal p)] in
theorem diff_ext (o : IsOpen Ω) {g : X → ℝ} {w : Graph n p}
    (h : fixed Ω g z) : ∀ᵐ x ∂volume, x ∈ Ωᶜ → (z-w).fst x = g x - w.fst x := by
  filter_upwards [(ae_restrict_iff' o.measurableSet.compl).mp h,Lp.coeFn_sub z.fst w.fst]
    with x hx he
  intro a
  change (z.fst - w.fst) x = _
  rw [he,Pi.sub_apply,hx a]

theorem outside (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (o : IsOpen Ω)
    (hz : XS s z) (hZ : ∀ i, XS s (Z i)) (h : WeakLimit Z z)
    (hf : ∀ i, fixed Ω u (Z i)) : fixed Ω u z := by
  let D := fun i : ℕ => Ωᶜ ∩ ball (0:X) (i:ℝ)
  have m (i) : MeasurableSet (D i) := o.measurableSet.compl.inter measurableSet_ball
  have fin (i) : volume (D i) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have e (i) : ∀ᵐ x ∂volume, x ∈ D i → z.fst x = u x := by
    have t := local_graph hs hl hp hz hZ h (m i) (fin i)
    have tq : Tendsto (fun _ : ℕ => size p ((D i).indicator ((Z 0-z).fst : X → ℝ)))
        atTop (𝓝 0) := by
      refine t.congr' (Eventually.of_forall fun j => size_congr _ ?_)
      filter_upwards [diff_ext (w:=z) o (hf j),diff_ext (w:=z) o (hf 0)] with x h1 h2
      by_cases hx : x ∈ D i
      · rw [indicator_of_mem hx,indicator_of_mem hx,h1 hx.1,h2 hx.1]
      simp [hx]
    have eq := tendsto_nhds_unique tendsto_const_nhds tq
    filter_upwards [zero_of_size _ (m i) eq,diff_ext (w:=z) o (hf 0)] with x h1 h2
    intro hx
    exact (sub_eq_zero.mp ((h2 hx.1).symm.trans (h1 hx))).symm
  apply (ae_restrict_iff' o.measurableSet.compl).mpr
  filter_upwards [ae_all_iff.mpr e] with x hx
  intro h'
  obtain ⟨i,hi⟩ := exists_nat_gt (dist x (0:X))
  exact hx i ⟨h',mem_ball.mpr hi⟩

end NonLocalLib.Application.C13.Compact
