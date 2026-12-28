module

public import NonLocalLib.Kernel.DegreeCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Empirical energies as sums over sample labels, with repetitions -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {η : ℝ → ℝ} {d p : ℕ} {r : ℝ} {v : X → ℝ}
    {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] {x : I → X}

def equalMass (I : Type*) [Fintype I] [MeasurableSpace I] :=
  (↑(Fintype.card I) : ℝ≥0∞)⁻¹ • (Measure.count : Measure I)

def weight (η : ℝ → ℝ) (d : ℕ) (r : ℝ) (x : I → X) (i j : I) :=
  η (dist (x i) (x j)/r) / r^d

theorem Profile.empirical_degree (h : Profile η) (d : ℕ) (hr : 0 < r)
    (H : MeasurePreserving x (equalMass I) μ) (i : I) :
    degree η μ d r (x i) = (∑ j, weight η d r x i j)/(Fintype.card I:ℝ) := by
  have hi := h.row (μ := μ) hr (x i)
  rw [degree,← H.map_eq,integral_map H.measurable.aemeasurable (by
    rw [H.map_eq]; exact hi.aestronglyMeasurable),equalMass,integral_smul_measure,integral_count]
  simp only [weight,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,← Finset.sum_div]
  ring

theorem Profile.empirical_energy (h : Profile η) (d : ℕ) (hr : 0 < r)
    (H : MeasurePreserving x (equalMass I) μ) (hv : MemLp v p μ) :
    energy η μ d p r v =
      (∑ i, ∑ j, weight η d r x i j * ‖v (x i)-v (x j)‖^p) /
        ((Fintype.card I:ℝ)^2 * r^p) := by
  let _ : SFinite (equalMass I) := by unfold equalMass; infer_instance
  have ht := H.prod H
  have hi := h.integrable hr hv
  have h' := (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (i j : I) : ((equalMass I).prod (equalMass I)).real {(i,j)} =
      ((Fintype.card I:ℝ)⁻¹)^2 := by
    rw [measureReal_def,← singleton_prod_singleton,Measure.prod_prod,equalMass,
      smul_apply,smul_apply,Measure.count_singleton,Measure.count_singleton]
    simp [sq]
  unfold energy
  rw [← ht.map_eq,integral_map ht.measurable.aemeasurable (by
    rw [ht.map_eq]; exact hi.aestronglyMeasurable)]
  change (∫ z, (pair η r p v ∘ Prod.map x x) z ∂(equalMass I).prod (equalMass I)) / _ = _
  rw [integral_fintype h',Fintype.sum_prod_type,pow_add]
  simp only [he,smul_eq_mul,Function.comp_apply,pair,Prod.map_fst,Prod.map_snd,weight]
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv,inv_pow]
  ring

#print axioms Profile.empirical_degree
#print axioms Profile.empirical_energy
end NonLocalLib.Kernel.RadialGraph
