module
public import NonLocalLib.Kernel.SliceFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null exceptions along almost all rays, without measurability of the original predicate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem ae_rescaling {P : E → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x : E ∂volume, ∀ᵐ t : ℝ ∂volume, P (t • x) := by
  rw [ae_iff] at h
  obtain ⟨Z,hZ,hm,h0⟩ := exists_measurable_superset_of_null h
  have ha : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : E ∂volume, t • x ∉ Z := by
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with t ht
    have hh : ∀ᵐ x : E ∂volume, x ∉ Z := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using h0
    exact (Measure.quasiMeasurePreserving_smul volume ht).tendsto_ae.eventually hh
  have hx : MeasurableSet {p : ℝ × E | p.1 • p.2 ∉ Z} :=
    hm.compl.preimage (measurable_fst.smul measurable_snd)
  have he := (Measure.ae_ae_comm (p:=fun t : ℝ => fun x : E => t • x ∉ Z) hx).mp ha
  exact he.mono fun _ h1 => h1.mono fun _ h2 => not_not.mp fun hf => h2 (hZ hf)

#print axioms ae_rescaling

end NonLocalLib.Kernel.Slicing
