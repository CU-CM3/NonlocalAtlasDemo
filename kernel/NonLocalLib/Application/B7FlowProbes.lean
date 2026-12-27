module

public import NonLocalLib.Application.B7FlowExtended
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Exclusion of infinite comparison weights away from the diagonal

Choose a countable subfamily separating all off-diagonal pairs before
intersecting the full-measure sets obtained from finite comparison energies.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

abbrev Probe (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {f : E → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

def separates (f : Probe E) := {z : E × E | f.val z.1 ≠ f.val z.2}

omit [MeasurableSpace E] [BorelSpace E] in
theorem separating {z : E × E} (h : z.1 ≠ z.2) : z ∈ ⋃ f : Probe E, separates f := by
  have h₀ : {z.2}ᶜ ∈ 𝓝 z.1 := isClosed_singleton.isOpen_compl.mem_nhds h
  obtain ⟨f,hf,hc,hd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) h₀
  have h₂ : f z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hf hh rfl)
  refine mem_iUnion.mpr ⟨⟨f,hd,hc⟩,?_⟩
  change f z.1 ≠ f z.2
  rw [he,h₂]
  exact one_ne_zero

theorem finite_off (hm : Measurable r)
    (h : ∀ f : Probe E, squared r f.val < ⊤) : Off r := by
  have ho (f : Probe E) : IsOpen (separates f) :=
    isOpen_ne_fun (f.property.1.continuous.comp continuous_fst)
      (f.property.1.continuous.comp continuous_snd)
  obtain ⟨I,hI,he⟩ := TopologicalSpace.isOpen_iUnion_countable separates ho
  have : Countable I := hI.to_subtype
  have ha (i : I) : ∀ᵐ z ∂ν, z ∈ separates i.val → r z ≠ ⊤ := by
    let f := i.val.val
    have hf : Measurable f := i.val.property.1.continuous.measurable
    have hg : Measurable (fun z : E × E => ENNReal.ofReal ((f z.1 - f z.2)^2)*r z) := by
      fun_prop
    filter_upwards [ae_lt_top hg (h i.val).ne] with z hz
    intro hh ht
    have hn : f z.1 - f z.2 ≠ 0 := sub_ne_zero.mpr hh
    exact hz.ne (ENNReal.mul_eq_top.mpr (Or.inl
      ⟨(ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hn)).ne',ht⟩))
  filter_upwards [ae_all_iff.mpr ha] with z hz
  intro hh
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (he.symm ▸ separating hh : z ∈ ⋃ i ∈ I, separates i)
  exact hz ⟨i,hi⟩ hz'

end NonLocalLib.Application.B7.Flow
