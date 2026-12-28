module

public import NonLocalLib.Application.P2Work
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Bounded bodies and the product integrals in (31) and (34)

An arbitrary bounded body is covered by finitely many horizons. The
local L² state property therefore implies global integrability of the
current position, even without a uniform bound on the local norms.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

def volumeOn (B : Set Vec3) := (volume : Measure Vec3).restrict B

theorem volume_finite (h : Bornology.IsBounded B) : IsFiniteMeasure (volumeOn B) :=
  isFiniteMeasure_restrict.mpr h.measure_lt_top.ne

theorem global_position (hb : Bornology.IsBounded B) (hr : 0 < δ)
    (hy : ∀ x ∈ B, MemLp (fun z => Y z - Y x) 2 ((volumeOn B).restrict (ball x δ))) :
    Integrable Y (volumeOn B) := by
  have ht : TotallyBounded B := hb.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨D,hD,hf,hc⟩ := Metric.finite_approx_of_totallyBounded ht δ hr
  have hi : IntegrableOn Y (⋃ x ∈ D, ball x δ) (volumeOn B) := by
    let := volume_finite hb
    rw [integrableOn_finite_biUnion hf]
    intro x hx
    have hh := (hy x (hD hx)).integrable (by norm_num)
    have hl := hh.add (integrable_const (Y x))
    simpa [IntegrableOn,Pi.add_def] using hl
  have hi' := hi.mono_set hc
  simpa [IntegrableOn,volumeOn,Measure.restrict_restrict_of_subset (Subset.rfl : B ⊆ B)] using hi'

open Classical in
/-- The force is defined on the body product by zero extension outside
each reference horizon. -/
def localize (δ : ℝ) (F : Vec3 → Vec3 → Vec3) (x y : Vec3) :=
  if y ∈ ball x δ then F x y else 0

theorem symmetry (δ : ℝ) (x y : Vec3) : x ∈ ball y δ ↔ y ∈ ball x δ := by
  simp [mem_ball,dist_comm]

theorem supported (δ : ℝ) (F : Vec3 → Vec3 → Vec3) (x y : Vec3) (h : y ∉ ball x δ) :
    localize δ F x y = 0 := by simp [localize,h]

theorem diff_integrable [SFinite μ] (h : Integrable (uncurry F) (μ.prod μ)) :
    Integrable (uncurry (directed F)) (μ.prod μ) := h.sub h.swap

/-- The pairwise force restricted to incident bonds. -/
def incident (δ : ℝ) := {z : Vec3 × Vec3 | z.2 ∈ ball z.1 δ}

theorem measurable_incident (δ : ℝ) : MeasurableSet (incident δ) :=
  measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const

theorem local_integrable (h : IntegrableOn (uncurry F) (incident δ) (μ.prod μ)) :
    Integrable (uncurry (localize δ F)) (μ.prod μ) := by
  convert h.integrable_indicator (measurable_incident _) using 1
  funext z
  simp [Function.uncurry,localize,incident,Set.indicator]

#print axioms global_position

end NonLocalLib.Application.P2.Body
