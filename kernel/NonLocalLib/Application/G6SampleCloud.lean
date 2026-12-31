module

public import NonLocalLib.Application.G6DirichletLimits
public import NonLocalLib.Application.G6SpectralLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing an independent sample by one transport cloud
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

/-- Two different labels almost surely have different positions. This
uses the joint law, not just its two marginals. -/
theorem no_collision (h : Region D μ ρ a b) (hw : Draws P μ Z)
    {i j : ℕ} (hij : i ≠ j) : ∀ᵐ ω ∂P, Z i ω ≠ Z j ω := by
  let := h.nontrivial
  have hi := hw.law i
  have hj := hw.law j
  have hm := ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map
    hi.measurable.aemeasurable hj.measurable.aemeasurable (hw.joint.indepFun hij)
  rw [hi.map_eq,hj.map_eq] at hm
  have hp : MeasurePreserving (fun ω => (Z i ω,Z j ω)) P (μ.prod μ) :=
    ⟨hi.measurable.prodMk hj.measurable,hm⟩
  have hd : MeasurableSet (Set.diagonal E) := measurableSet_diagonal
  have hn (x : E) : μ {x} = 0 := by
    rw [h.law]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)
  rw [ae_iff]
  simp only [not_ne_iff]
  change P ((fun ω => (Z i ω,Z j ω)) ⁻¹' Set.diagonal E) = 0
  rw [hp.measure_preimage hd.nullMeasurableSet,Measure.prod_apply hd]
  have hz (x : E) : μ (Prod.mk x ⁻¹' Set.diagonal E) = 0 := by
    convert hn x using 2
    ext y
    exact eq_comm
  simp [hz]

theorem distinct_labels (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, Function.Injective (fun i => Z i ω) := by
  have hq : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → Z i ω ≠ Z j ω := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ he => (he hij).elim
    exact (no_collision h hw hij).mono fun _ hn _ => hn
  exact hq.mono fun _ hh i j he => by_contra fun hne => hh i j hne he

/-- The cloud carries every observed label once. -/
def observed (S : Sampling μ (pointsLaw z) (stepSize ε))
    (hz : Function.Injective z) : Cloud S where
  x _ i := z i.val
  push := pointsLaw_labels z
  inj _ := fun _ _ h => Fin.ext (hz h)

theorem sampled (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε →
    let z := fun i => Z i ω
    ∃ (S : Sampling μ (pointsLaw z) (stepSize ε)) (C : Cloud S),
      (∀ n, MapsTo (S.move n) D D) ∧ ∀ n i, C.x n i = z i.val := by
  filter_upwards [matched h hw,distinct_labels h hw] with ω hω hinj
  intro ε hε z
  obtain ⟨_,hm⟩ := hω
  obtain ⟨S,_,hs⟩ := hm ε hε
  exact ⟨S,observed S hinj,hs,fun _ _ => rfl⟩

theorem split_energy (D : Set E) (ρ : E → ℝ) {s : ℝ} (hs : 0 < s) (u : E → ℝ) :
    limitEnergy D ρ s u = ENNReal.ofReal s * limitEnergy D ρ 1 u := by
  unfold limitEnergy
  split
  · rw [one_mul,ENNReal.ofReal_mul hs.le]
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne']

#print axioms no_collision
#print axioms distinct_labels
#print axioms sampled
#print axioms split_energy

end NonLocalLib.Application.G6.Physical
