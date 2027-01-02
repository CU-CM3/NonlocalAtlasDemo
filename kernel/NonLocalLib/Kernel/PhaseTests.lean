module

public import NonLocalLib.Kernel.PhaseUnitTime
public import NonLocalLib.Kernel.SelectionBranches
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant time tests in the weak and weak-star topologies

On the unit time interval we lift an arbitrary continuous linear
functional on the spatial space. The L² test is itself a continuous
linear functional. The weak-star test belongs to the L¹ predual.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PhaseTests

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Times (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] := Lp E p (time 1)

def line (p : ℝ≥0∞) [Fact (1 ≤ p)] : E →L[ℝ] Times p E :=
  Lp.constL p (time 1) ℝ

theorem line_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : E) :
    ⇑(line p v) =ᵐ[time 1] fun _ => v := Lp.coeFn_const _ _ _

def weakLimit (f : ℝ → Times 2 E) (v : Times 2 E) : Prop :=
  ∀ L : Times 2 E →L[ℝ] ℝ, Tendsto (fun ε => L (f ε)) (𝓝[>] 0) (𝓝 (L v))

def test (L : E →L[ℝ] ℝ) : Times 2 E →L[ℝ] ℝ :=
  (innerSL ℝ (Const (time 1) 1)).comp (L.compLpL 2 (time 1))

theorem test_line (L : E →L[ℝ] ℝ) (v : E) : test L (line 2 v) = L v := by
  change ⟪Const (time 1) 1,L.compLpL 2 (time 1) (line 2 v)⟫ = _
  rw [L2.inner_def]
  have he : (fun t => ⟪Const (time 1) 1 t,L.compLpL 2 (time 1) (line 2 v) t⟫)
      =ᵐ[time 1] fun _ => L v := by
    filter_upwards [const_ae (time 1) 1,L.coeFn_compLpL (line 2 v),line_ae 2 v] with t h₁ h₂ h₃
    simp [h₁,h₂,h₃]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

def pairing (g : Times 1 (E →L[ℝ] ℝ)) (v : Times ∞ E) := ∫ t, (g t) (v t) ∂time 1

def starLimit (f : ℝ → Times ∞ E) (v : Times ∞ E) : Prop :=
  ∀ g : Times 1 (E →L[ℝ] ℝ),
    Tendsto (fun ε => pairing g (f ε)) (𝓝[>] 0) (𝓝 (pairing g v))

theorem constant_test_integrable (L : E →L[ℝ] ℝ) (v : Times ∞ E) :
    Integrable (fun t => (line 1 L t) (v t)) (time 1) := by
  have hi := (Lp.memLp (L.compLpL ∞ (time 1) v)).integrable le_top
  apply hi.congr
  filter_upwards [L.coeFn_compLpL v,line_ae 1 L] with t h₁ h₂
  rw [h₁,h₂]

theorem pair_line (L : E →L[ℝ] ℝ) (v : E) :
    pairing (line 1 L) (line ∞ v) = L v := by
  have he : (fun t => (line 1 L t) (line ∞ v t)) =ᵐ[time 1] fun _ => L v := by
    filter_upwards [line_ae 1 L,line_ae ∞ v] with t h₁ h₂
    rw [h₁,h₂]
  rw [pairing,integral_congr_ae he,integral_const,probReal_univ,one_smul]

open SelectionLimit

theorem stabilizes (L : E →L[ℝ] ℝ) (x : ℝ → E) (he : ∀ s, L (x s) = s)
    {u q : ℝ → ℝ} (h : ∀ᶠ ε in 𝓝[>] 0, u ε ≠ 0 ∧ AbsoluteGraph.Supports (u ε) (q ε)) :
    (∃ v, weakLimit (fun ε => line 2 (x (q ε))) v) ↔
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ ε in 𝓝[>] 0, q ε = s := by
  constructor
  · rintro ⟨v,hv⟩
    have H := hv (test L)
    simp only [test_line,he] at H
    exact ⟨_,(criterion h).mp H⟩
  rintro ⟨s,_,hs⟩
  refine ⟨line 2 (x s),fun L' => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hs] with ε hε
  rw [hε]

theorem no_weak {x : ℝ → E} (L : E →L[ℝ] ℝ) (h : ∀ ε, L (x ε) = side ε) :
    ¬ ∃ v, weakLimit (fun ε => line 2 (x ε)) v := by
  rintro ⟨v,hv⟩
  have H := hv (test L)
  simp only [test_line,h] at H
  exact no_limit _ H

theorem no_star {x : ℝ → E} (L : E →L[ℝ] ℝ) (h : ∀ ε, L (x ε) = side ε) :
    ¬ ∃ v, starLimit (fun ε => line ∞ (x ε)) v := by
  rintro ⟨v,hv⟩
  have H := hv (line 1 L)
  simp only [pair_line,h] at H
  exact no_limit _ H

end NonLocalLib.Kernel.PhaseTests
