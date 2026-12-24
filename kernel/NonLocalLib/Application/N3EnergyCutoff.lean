module

public import NonLocalLib.Application.N3EnergyPhysical
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Continuity away from the kernel singularity

A monotone profile can have jumps. After removing only
the displacements shorter than r, its even density is
bounded and continuous at almost every translated point.
No regularity of the untranslated profile at zero is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {q : ℝ → ℝ≥0} {r δ : ℝ}

def cutoff (q : ℝ → ℝ≥0) (r s : ℝ) := if r ≤ |s| then (q |s| : ℝ) else 0

theorem cutoff_meas (p : Radial q δ) (r : ℝ) : Measurable (cutoff q r) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop : Measurable (fun t : ℝ => |t|)))
    (by have h := p.measurable;fun_prop) measurable_const

theorem cutoff_bound (mono : AntitoneOn q (Ioi 0)) (hr : 0 < r) (s : ℝ) :
    |cutoff q r s| ≤ (q r : ℝ) := by
  unfold cutoff
  split
  next h =>
    rw [abs_of_nonneg (by positivity : 0 ≤ (q |s| : ℝ))]
    exact NNReal.coe_le_coe.mpr (mono hr (hr.trans_le h) h)
  rw [abs_zero]
  positivity

theorem monotone_branch (mono : AntitoneOn q (Ioi 0)) (hr : 0 < r) :
    Antitone (fun t => (q (max r t) : ℝ)) :=
  fun _ _ le => NNReal.coe_le_coe.mpr
    (mono (hr.trans_le (le_max_left _ _)) (hr.trans_le (le_max_left _ _)) (max_le_max le_rfl le))

theorem cutoff_ae (mono : AntitoneOn q (Ioi 0)) (hr : 0 < r) :
    ∀ᵐ s ∂volume, ContinuousAt (cutoff q r) s := by
  let G := fun t => (q (max r t) : ℝ)
  have a : ∀ᵐ s ∂volume, ContinuousAt G s := by
    rw [ae_iff]
    exact (monotone_branch mono hr).countable_not_continuousAt.measure_zero volume
  have b : ∀ᵐ s ∂volume, ContinuousAt G (-s) := by
    simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae a
  have n : ∀ᵐ s ∂volume, s ≠ r ∧ s ≠ -r := by
    exact (show ∀ᵐ s ∂volume, s ≠ r by simp [ae_iff]).and
      (show ∀ᵐ s ∂volume, s ≠ -r by simp [ae_iff])
  filter_upwards [a,b,n] with s ha hb hn
  have ne : |s| ≠ r := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h];exact hn.1
    rw [abs_of_nonpos h]
    exact fun e => hn.2 (by linarith)
  rcases ne.lt_or_gt with h|h
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [continuousAt_id.abs.eventually (Iio_mem_nhds h)] with t ht
    exact (ite_eq_right (not_le.mpr ht)).symm
  have hg : ContinuousAt G |s| := by
    rcases le_total 0 s with hs|hs
    · rw [abs_of_nonneg hs];exact ha
    rw [abs_of_nonpos hs];exact hb
  apply (hg.comp continuousAt_id.abs).congr
  filter_upwards [continuousAt_id.abs.eventually (Ioi_mem_nhds h)] with t ht
  have h' : r ≤ |t| := le_of_lt ht
  simp only [comp_apply,G,cutoff,ite_eq_left h',max_eq_right h']

#print axioms cutoff_ae

end NonLocalLib.Application.N3.Mixed
