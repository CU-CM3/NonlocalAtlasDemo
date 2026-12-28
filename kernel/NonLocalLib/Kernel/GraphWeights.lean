module

public import NonLocalLib.Kernel.TimeMatching
public import NonLocalLib.Kernel.InverseContinuity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Allocating time to a countable set of jumps

A finite atomic measure puts positive mass at every designated time.
Adding its distribution function to calendar time produces a strictly
increasing right-continuous clock with gaps at all those times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function
open InverseClock

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

theorem weights {D : Set ℝ} (hd : D.Countable) (hp : ∀ t ∈ D, 0 < t) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Iic 0) = 0 ∧ ∀ t ∈ D, 0 < μ {t} := by
  obtain ⟨f,hf⟩ := (hd.insert 1).exists_eq_range (insert_nonempty _ _)
  let ν (i : ℕ) := ((2:ℝ≥0∞)⁻¹ ^ i) • Measure.dirac (f i)
  let μ := Measure.sum ν
  refine ⟨μ,⟨?_⟩,?_,?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [ν,smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,
      ENNReal.tsum_geometric_two]
    norm_num
  · rw [Measure.sum_apply _ measurableSet_Iic]
    apply tsum_eq_zero_iff.mpr
    intro i
    have h : f i ∈ insert (1:ℝ) D := by rw [hf]; exact mem_range_self _
    have hh : 0 < f i := h.elim (fun e => e.symm ▸ one_pos) (hp _)
    simp [ν,Measure.dirac_apply',hh.not_ge]
  intro t ht
  obtain ⟨i,rfl⟩ : t ∈ range f := hf ▸ mem_insert_of_mem _ ht
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  apply lt_of_lt_of_le _ (le_tsum _ i)
  simp only [ν,smul_apply,Measure.dirac_apply_of_mem (mem_singleton _),smul_eq_mul,mul_one]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ ((ENNReal.inv_pos.mpr (by norm_num)).ne'))

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def expanded (μ : Measure ℝ) (t : ℝ) := t + μ.real (Iic t)

theorem expanded_mono : StrictMono (expanded μ) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (measureReal_mono (Iic_subset_Iic.mpr h.le))

theorem expanded_path (h : μ (Iic 0) = 0) : Path (expanded μ) := by
  refine ⟨by simp [expanded,measureReal_def,h],expanded_mono.strictMonoOn _,?_,?_⟩
  · intro t _
    have hu : (⋂ r : ℝ, ⋂ (_ : t < r), Iic r) = Iic t := by
      ext s
      simp only [mem_iInter,mem_Iic]
      refine ⟨fun hs => le_of_forall_gt_imp_ge_of_dense hs,fun hs r hr => hs.trans hr.le⟩
    have ht := tendsto_measure_biInter_gt (μ := μ) (s := Iic) (a := t)
      (fun _ _ => measurableSet_Iic.nullMeasurableSet)
      (fun _ _ _ he => Iic_subset_Iic.mpr he) ⟨t+1,lt_add_one _,measure_ne_top _ _⟩
    rw [hu] at ht
    apply continuousWithinAt_Ioi_iff_Ici.mp
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).add
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht)
  intro t
  refine ⟨max t 0+1,by positivity,?_⟩
  exact ((le_max_left t 0).trans_lt (lt_add_one _)).trans_le
    (le_add_of_nonneg_right measureReal_nonneg)

#print axioms weights
#print axioms expanded_path

end NonLocalLib.Kernel.Skorokhod
