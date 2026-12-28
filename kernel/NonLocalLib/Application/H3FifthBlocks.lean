module

public import NonLocalLib.Application.H3
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Equal laws of independent vector jump blocks
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {m n k : ℕ}


def intervalBlock (Y : ℕ → Ω → E) (k m : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range m, Y (k+j) ω

def walk (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, Y j ω

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem walk_diff (hn : k ≤ n) (Y : ℕ → Ω → E) (ω : Ω) :
    walk Y n ω - walk Y k ω = intervalBlock Y k (n-k) ω := by
  unfold walk intervalBlock
  have h := Finset.sum_range_add (fun j => Y j ω) k (n-k)
  rw [Nat.add_sub_of_le hn] at h
  rw [h,add_sub_cancel_left]

theorem independent_block (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (k m : ℕ) :
    IdentDistrib (intervalBlock Y k m) (walk Y m) P P := by
  let W (k : ℕ) (ω : Ω) (j : Fin m) := Y (k+j.val) ω
  have hW (k : ℕ) : Measurable (W k) := Measurable.of_eval fun _ => hm _
  have hpi (k : ℕ) : P.map (W k) = Measure.pi (fun _ : Fin m => P.map (Y 0)) := by
    have hk : Function.Injective (fun i : Fin m => k+i.val) := by
      intro i j h
      exact Fin.ext (Nat.add_left_cancel h)
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin m =>
      (hm (k+i.val)).aemeasurable)).mp (hi.precomp hk)
    simp_rw [fun i => (hd (k+(i : Fin m).val)).map_eq] at h
    exact h
  have he : IdentDistrib (W k) (W 0) P P :=
    ⟨(hW _).aemeasurable,(hW _).aemeasurable,(hpi k).trans (hpi 0).symm⟩
  have hs : Measurable (fun z : Fin m → E => ∑ i, z i) :=
    (continuous_finsetSum _ fun i _ => continuous_apply i).measurable
  have eq (k : ℕ) : (fun z : Fin m → E => ∑ i, z i) ∘ W k = intervalBlock Y k m := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun i => Y (k+i) ω) m
  have e₀ : intervalBlock Y 0 m = walk Y m := by
    funext ω
    simp [intervalBlock,walk]
  simpa only [eq,e₀] using he.comp hs

#print axioms independent_block

end Spatial

end NonLocalLib.Application.H3Fifth
