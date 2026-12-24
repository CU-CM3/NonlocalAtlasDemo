module

public import NonLocalLib.Application.E6EulerWhole
import Mathlib.Tactic.Positivity

/-!
# E6 · Mild solvability and the very weak identity for all signed L¹ data

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011).
Theorem 8.4 and (8.8), PDF p. 28, with (1.1) and (1.3), PDF p. 3.
SHA256 0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.

For the paper take Euclidean space, Lebesgue measure and c equal to half
the positive constant in (1.3). The result allows every positive c.
The generator uses the stationary jump form on bounded integrable
inputs and its unique continuous extension to L¹. The implicit formula
determines the mild path independently of any solver choices. The
weak identity uses the symmetric second-difference representation
with the same normalization and arbitrary smooth compact space-time
tests on the open positive half-line.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerFull
open MeasureTheory Real Set Filter Topology Module
open E6Mild E6MildTests NonLocalLib.Kernel.ContractiveExtension
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {κ : Measure (X × X)}
    {m : ℝ} {J K : Resolver ν}

theorem canonical (hm : 0 < m) (hJ : Stationary ν κ m J) (hK : Stationary ν κ m K)
    (h : ℝ) (hh : 0 < h) : J h = K h := by
  funext f
  obtain ⟨G,hG⟩ := hJ h hh f
  obtain ⟨H,hH⟩ := hK h hh f
  apply Subtype.ext
  apply Lp.ext
  exact E6Elliptic.unique hm hh (L1.integrable_coeFn _) hG hH

theorem unique (hm : 0 < m) (hJ : Stationary ν κ m J) (hK : Stationary ν κ m K)
    {f : Lp ℝ 1 ν} {U V : ℝ≥0 → Lp ℝ 1 ν} (hU : Mild J f U) (hV : Mild K f V) :
    V = U := by
  apply Mild.unique (J := J) (f := f) _ hU
  refine ⟨hV.1,hV.2.1,?_⟩
  intro t ht
  apply (hV.2.2 t ht).congr'
  exact Eventually.of_forall fun n => by
    simp only [euler,step,canonical hm hJ hK _ (E6EulerGrid.width_pos ht n)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c : ℝ}

-- claim: E6-t8-4@1
/-- Theorem 8.4. The bounded-data resolvent and the flow are constructed.
For every signed integrable datum the unique mild path satisfies (8.8).
Uniqueness is asserted in the mild class. -/
theorem general_data (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hcrit : m ≤ max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ)) :
    ∃ J : Resolver μ, ∃ T, BoundedFlow (jumps μ σ c) m J T ∧
      ∀ f : Lp ℝ 1 μ, ∃ U, Mild J f U ∧ VeryWeak μ σ c m U ∧
        ∀ K : Resolver μ, Stationary μ (jumps μ σ c) m K →
        ∀ V, Mild K f V → V = U := by
  have hn : 0 < (finrank ℝ E:ℝ) := by
    exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hm1 := hcrit.trans ((div_le_one hn).mpr
    (max_le (sub_le_self _ hσ.1.le) hn.le))
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional μ hσ hc hm
  refine ⟨J,T,hT,?_⟩
  intro f
  obtain ⟨U,hU,hV,_⟩ := E6MildTests.mild hσ hm hcrit hT
    (E6EulerWhole.bounded_weak hσ hm hm1 hc hT) f
  exact ⟨U,hU,hV,fun _ hK _ => unique hm hT.equation hK hU⟩

#print axioms general_data

end NonLocalLib.Application.E6EulerFull
