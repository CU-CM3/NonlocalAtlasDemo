module

public import NonLocalLib.Application.N11EvenUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — limits of the two normalized ratios on the graded family

Positive real endpoints rule out any convention for an empty spectrum.
The two little-o bounds hold along the same sequence of depths.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Refined

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Triangulation NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Corner.Grid

variable {s : ℝ}

def plainScale (s : ℝ) (m n : ℕ) :=
  (largest m / smallest m n)^((2:ℝ)-2*s) * (Fintype.card (Label m n):ℝ)^s

def rowScale (s : ℝ) (m n : ℕ) := (Fintype.card (Label m n):ℝ)^s

def VanishingOrders (s : ℝ) :=
  ∃ n : ℕ → ℕ,
    Tendsto (fun k => largest (k+1)) atTop (𝓝 0) ∧
    Tendsto (fun k => Fintype.card (Label (k+1) (n k))) atTop atTop ∧
    Tendsto (fun k => spectralRatio (matrix s (valid k) (n k)) /
      plainScale s (k+1) (n k)) atTop (𝓝 0) ∧
    Tendsto (fun k => spectralRatio (preconditioned s (valid k) (n k)) /
      rowScale s (k+1) (n k)) atTop (𝓝 0)

theorem vanishing (hp : 0 < s) (ht : 2*s < 1) (hf : GradedFailure s ht) : VanishingOrders s := by
  obtain ⟨n,hh,hn,_,_,hb⟩ := hf
  have scale₁ (k : ℕ) : 0 < plainScale s (k+1) (n k) := by
    have h := scale_pos (n k)
    have hc : 0 < (Fintype.card (Label (k+1) (n k)):ℝ) := by exact_mod_cast Fintype.card_pos
    unfold plainScale largest smallest
    positivity
  have scale₂ (k : ℕ) : 0 < rowScale s (k+1) (n k) := by
    have hc : 0 < (Fintype.card (Label (k+1) (n k)):ℝ) := by exact_mod_cast Fintype.card_pos
    exact rpow_pos_of_pos hc _
  have he (k : ℕ) := graded_endpoints hp ht (valid k) (n k)
  refine ⟨n,hh,hn,tendsto_order.2 ⟨?_,?_⟩,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro c hc
    exact Eventually.of_forall fun k =>
      hc.trans_le (div_nonneg (zero_le_one.trans (he k).1.one_le) (scale₁ k).le)
  · intro c hc
    filter_upwards [hb c hc] with k hk
    rw [div_lt_iff₀ (scale₁ k),plainScale,← mul_assoc]
    exact hk.1
  · intro c hc
    exact Eventually.of_forall fun k =>
      hc.trans_le (div_nonneg (zero_le_one.trans (he k).2.one_le) (scale₂ k).le)
  intro c hc
  filter_upwards [hb c hc] with k hk
  exact (div_lt_iff₀ (scale₂ k)).mpr hk.2

#print axioms vanishing

end NonLocalLib.Application.N11.Critical.Refined
