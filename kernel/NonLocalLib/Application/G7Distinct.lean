module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Sequence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Almost sure separation from each other and from both labels
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open G7Sampling

variable {n : ℕ}

theorem different (i j : Fin (n+1)) (hij : i ≠ j) :
    ∀ᵐ z ∂sample law (n+1), z i ≠ z j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i
  let T := {p : UnitAddCircle × (Fin n → UnitAddCircle) | p.2 k = p.1}
  have ht : MeasurableSet T :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) measurable_fst
  have he : MeasurePreserving e (sample law (n+1)) (law.prod (sample law n)) :=
    measurePreserving_piFinSuccAbove (fun _ => law) i
  have hg (x : UnitAddCircle) : sample law n (Prod.mk x ⁻¹' T) = 0 :=
    ((measurePreserving_eval (fun _ => law) k).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet).trans (one_null x)
  have hz : sample law (n+1) (e ⁻¹' T) = 0 := by
    rw [he.measure_preimage ht.nullMeasurableSet,Measure.prod_apply ht]
    simp [hg]
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro z hz'
  exact (not_ne_iff.mp hz').symm

theorem avoids (i : Fin (n+1)) (b : Bool) :
    ∀ᵐ z ∂sample law (n+1), z i ≠ loc b := by
  rw [ae_iff]
  apply measure_mono_null _
    (((measurePreserving_eval (fun _ : Fin (n+1) => law) i).measure_preimage
      (measurableSet_singleton (loc b)).nullMeasurableSet).trans (one_null _))
  intro z hz
  exact not_ne_iff.mp hz

theorem fresh (n : ℕ) :
    ∀ᵐ z ∂sample law (n+1), Function.Injective (posn z) := by
  have hi : ∀ᵐ z ∂sample law (n+1), ∀ i j, i ≠ j → z i ≠ z j := by
    simp only [ae_all_iff]
    exact fun i j hij => different i j hij
  have ha : ∀ᵐ z ∂sample law (n+1), ∀ i b, z i ≠ loc b :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun b => avoids i b
  filter_upwards [hi,ha] with z hz hn
  rintro (b|i) (c|j) h
  · exact congrArg Sum.inl (loc_injective h)
  · exact False.elim (hn j b h.symm)
  · exact False.elim (hn i c h)
  exact congrArg Sum.inr (of_not_not fun hij => hz i j hij h)

theorem all_fresh : ∀ᵐ x ∂iid, ∀ n : ℕ, Function.Injective (posn (first (n+1) x)) :=
  ae_all_iff.mpr fun n => (marginal (n+1)).quasiMeasurePreserving.ae (fresh n)

end NonLocalLib.Application.G7.Endpoint
