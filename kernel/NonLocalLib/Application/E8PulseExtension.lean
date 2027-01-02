module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseCore
public import NonLocalLib.Application.E8PulseRestart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Extending the contracting solution maps to all initial states
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

def Near (J : X →L[ℝ] H) (a : ℝ) (x y : X) :=
  ∀ T z w, Solution J T z w → a ∈ Icc 0 T → dist y (w a) ≤ dist x z

theorem approximate (hj : Realizes α c J) (ht : 0 < T) (x : X) :
    ∃ (z : ℕ → X) (w : ℕ → ℝ → X), Tendsto z atTop (𝓝 x) ∧
      ∀ n, Solution J T (z n) (w n) := by
  obtain ⟨z,hz,h⟩ := mem_closure_iff_seq_limit.mp (dense hj x)
  have he (n : ℕ) : ∃ w, Solution J T (z n) w := by
    obtain ⟨p,g,k,hp,hk⟩ := regular hj (hz n)
    exact (evolve hj ht hk hp).imp fun _ hu => hu.1
  choose w hw using he
  exact ⟨z,w,h,hw⟩

theorem extend_one (hj : Realizes α c J) (a : ℝ) (x : X) : ∃ y, Near J a x y := by
  by_cases ha : 0 ≤ a
  · have ht := add_pos_of_nonneg_of_pos ha zero_lt_one
    have h : a ∈ Icc 0 (a+1) := ⟨ha,by linarith⟩
    obtain ⟨z,w,hz,hw⟩ := approximate hj ht x
    have hc : CauchySeq (fun n => w n a) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hε
      exact ⟨N,fun i hi j hj' => ((hw i).compare (hw j) h h).trans_lt (hN i hi j hj')⟩
    obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y,fun _ _ _ hu ht' => le_of_tendsto_of_tendsto
      (hy.dist tendsto_const_nhds) (hz.dist tendsto_const_nhds)
      (.of_forall fun n => (hw n).compare hu h ht')⟩
  exact ⟨x,fun _ _ _ _ ht => (ha ht.1).elim⟩

theorem Near.compare {r s : X} (hx : Near J a x r) (hy : Near J a y s)
    (hj : Realizes α c J) (ha : 0 ≤ a) :
    dist r s ≤ dist x y := by
  have ht := add_pos_of_nonneg_of_pos ha zero_lt_one
  have h : a ∈ Icc 0 (a+1) := ⟨ha,by linarith⟩
  obtain ⟨z,w,hz,hw⟩ := approximate hj ht y
  have he : dist r s ≤ dist x y + dist y y := by
    apply ge_of_tendsto (((tendsto_const_nhds (x := x)).dist hz).add ((tendsto_const_nhds (x := y)).dist hz))
    filter_upwards with n
    exact (dist_triangle r (w n a) s).trans (add_le_add (hx _ _ _ (hw n) h)
      (by rw [dist_comm]; exact hy _ _ _ (hw n) h))
  simpa using he

end NonLocalLib.Application.E8.Pulse
