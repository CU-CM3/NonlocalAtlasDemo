module

public import NonLocalLib.Application.C13CompactDominated
public import NonLocalLib.Application.C13CompactLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The compact part of the Bessel potential on bounded sets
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

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

theorem head_limit (hs : 0 < s) (hp : 1 < p) (hw : WeakLimit w 0)
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) (m : ℕ) :
    Tendsto (fun i => size p (S.indicator (part (lawG n s) (zone s m) (w i))))
      atTop (𝓝 0) := by
  have := probG n hs
  have hc := conj_ex hp
  let a := p/(p-1)
  let k := (zone s m).indicator (g (n:=n) s)
  have hk : InP a k := capped hs (exp_gt hc.symm) m
  obtain ⟨M,_,hM⟩ := hw.bound
  refine bounded_limit (B:=M * size a k) hS hfin (one_pos.trans hp)
    (fun i => (part_mem (ν:=lawG n s) (zone_meas n s m) hp (Lp.memLp (w i))).1) ?_ ?_
  · intro x
    simp only [part_pair hs (zone_meas n s m)]
    exact pair_null hw hc (shifted_mem hk x).1
  intro i x
  rw [part_pair hs (zone_meas n s m),Real.norm_eq_abs]
  obtain ⟨hx,e⟩ := shifted_mem hk x
  refine (pair_bound hc (Lp.memLp (w i)) hx).trans ?_
  rw [e]
  exact mul_le_mul_of_nonneg_right (by rw [size,← Lp.norm_def]; exact hM i) (size_nn _ _)

theorem sum_part (hs : 0 < s) (hD : MeasurableSet D) (u : LpR n p) :
    (smoothOp n p hs u : X → ℝ) =ᵐ[volume]
      part (lawG n s) D u + part (lawG n s) Dᶜ u := by
  have := probG n hs
  have h := Gop_ae hs ENNReal.ofReal_ne_top u
  rw [← meanG hs] at h
  filter_upwards [h, sectionIntegrable (lawG n s) Fact.out ENNReal.ofReal_ne_top
    (moved (movePoint n) (lawG n s) (Lp.memLp u))] with x hx hi
  change smoothOp n p hs u x = _ at hx
  rw [hx,Pi.add_apply]
  exact (integral_add_compl hD hi).symm

end NonLocalLib.Application.C13.Compact
