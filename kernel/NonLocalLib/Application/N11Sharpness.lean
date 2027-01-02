module

public import NonLocalLib.Application.N11RefinedBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — counterexample along a sequence with maximum diameter tending to zero

The sequence is chosen before the lower constant. At outer level k+1
choose a depth that defeats the constant 1/(k+1) on both ratios. This
absorbs any growth of the local exterior estimate with the outer level.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Refined

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Corner.Grid Triangulation

variable {s : ℝ}

theorem valid (k : ℕ) : 1 ≤ k+1 := Nat.succ_le_succ (Nat.zero_le k)

theorem level_limit (a : ℝ) :
    Tendsto (fun k : ℕ => a / ((k+1:ℕ):ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Both estimates fail as lower bounds on one sequence of shape-regular,
locally quasi-uniform meshes of the same triangle. The two diameters are
attained. All boundary vertices are retained, as required on p. 7. -/
def GradedFailure (s : ℝ) (ht : 2*s < 1) : Prop :=
  ∃ n : ℕ → ℕ,
    Tendsto (fun k => largest (k+1)) atTop (𝓝 0) ∧
    Tendsto (fun k => Fintype.card (Label (k+1) (n k))) atTop atTop ∧
    (∀ k, let M := triangulation (valid k) (n k) ht
      M.body = tile .tip 1 ∧
      IsLeast (Set.range (fun i => diam (M.T i))) (smallest (k+1) (n k)) ∧
      IsGreatest (Set.range (fun i => diam (M.T i))) (largest (k+1))) ∧
    (∀ k, ∀ (v : Coeff (Label (k+1) (n k))) (i : Label (k+1) (n k)),
      let E := physicalEntry ht (functionAt (n:=n k) (valid k))
      (matrix s (valid k) (n k) v i = ∑ j, E i j * v j) ∧
      (preconditioned s (valid k) (n k) v i = (∑ j, E i j * v j) / E i i)) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ k : ℕ in atTop, below s (valid k) (n k) c

-- claim: N11-t5@2
/-- Equations (25) and (26), if read as uniform two-sided spectral
orders, fail simultaneously for each 0 < s < 1/2 in dimension two.
This does not weaken the upper estimates or the spectral inclusions. -/
theorem refined_obstruction (hp : 0 < s) (ht : 2*s < 1) : GradedFailure s ht := by
  have h (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ below s (valid k) j (1 / ((k+1:ℕ):ℝ)) :=
    ((eventually_ge_atTop k).and (eventually_below hp ht (valid k)
      (one_div_pos.mpr (real_pos (valid k))))).exists
  choose n hn hd using h
  refine ⟨n,level_limit √2,?_,fun k =>
    ⟨fixed_domain (valid k) (n k) ht,exact_sizes (valid k) (n k) ht⟩,
    fun k => entries hp ht (valid k) (n k),?_⟩
  · refine tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => ?_) tendsto_id
    exact (show k ≤ 2*n k+3 by have := hn k; omega).trans (count_bound _ _)
  intro c hc
  filter_upwards [(level_limit 1).eventually_lt_const hc] with k hk
  exact below_mono s (valid k) _ (hd k) hk.le

#print axioms level_limit
#print axioms refined_obstruction

end NonLocalLib.Application.N11.Critical.Refined
