module

public import NonLocalLib.Application.T2Suprema
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# T2 · Maximum principle and total variation for the cell averages

Du, Huang and LeFloch, arXiv:1611.08726v1 (2016), (3.4) and
Lemma 3.1(ii)–(iv), equations (3.8)–(3.11), PDF pp. 8–9.
https://arxiv.org/pdf/1611.08726v1

The full line is retained. Infimum and supremum also cover bounded data
whose extrema are not attained. Total variation takes values in [0, ∞],
so a nonsummable sequence of jumps is never assigned variation zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Quadrature
open Set MeasureTheory NonLocalLib.Kernel.ConservativeStep
open scoped ENNReal

def variation (u : ℤ → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal |u i - u (i-1)|

lemma variation_forward (u : ℤ → ℝ) :
    variation u = ∑' i, ENNReal.ofReal |u (i+1) - u i| := by
  unfold variation
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun i => ENNReal.ofReal |u i - u (i-1)|)]
  simp

lemma variation_finite {u : ℤ → ℝ} (h : variation u ≠ ∞) :
    Summable (fun i => |u (i+1) - u i|) := by
  rw [variation_forward] at h
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h

namespace Mesh
variable {m : Mesh} {g : ℝ → ℝ → ℝ} {a b : ℝ} {u : ℤ → ℝ}

lemma variation_step (H : Admissible g a b) (hc : m.CFL g a b)
    (hu : ∀ i, u i ∈ Icc a b) : variation (m.forward g u) ≤ variation u := by
  by_cases ht : variation u = ∞
  · rw [ht]
    exact le_top
  have hi := variation_finite ht
  obtain ⟨_,hnew,hbound⟩ := m.grid.stencil.iterate H.flux
    (hc.stencil H ((hu 0).1.trans (hu 0).2)) hu hi 1
  simp only [Function.iterate_one] at hnew hbound
  rw [m.forward_eq, variation_forward, variation_forward,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hnew,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hi]
  exact ENNReal.ofReal_le_ofReal hbound

/-- No summability is needed for the maximum principle. -/
theorem evolution (H : Admissible g a b) (hc : m.CFL g a b)
    (hu : ∀ i, u i ∈ Icc a b) (n : ℕ) :
    let U := (m.forward g)^[n] u
    (∀ i, U i ∈ Icc a b) ∧ variation U ≤ variation u := by
  induction n with
  | zero => exact ⟨hu, le_rfl⟩
  | succ n ih =>
    obtain ⟨bound,tv⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨range_step H hc bound, (variation_step H hc bound).trans tv⟩

/-- Space cells and initial averages in (3.4). -/
def cell (m : Mesh) (i : ℤ) : Set ℝ :=
  Ico (((i:ℝ) - 1 / 2) * m.h) (((i:ℝ) + 1 / 2) * m.h)

def initial (m : Mesh) (f : ℝ → ℝ) (i : ℤ) : ℝ :=
  (∫ x in m.cell i, f x) / m.h

lemma cell_mass (m : Mesh) (i : ℤ) : volume.real (m.cell i) = m.h := by
  rw [cell, Real.volume_real_Ico,
    show ((i:ℝ) + 1/2) * m.h - ((i:ℝ) - 1/2) * m.h = m.h by ring,
    max_eq_left m.spacing.le]

lemma initial_range (m : Mesh) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h : ∀ᵐ x, f x ∈ Icc a b) (i : ℤ) : m.initial f i ∈ Icc a b := by
  have fi : IntegrableOn f (m.cell i) volume :=
    (hf.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hi (c : ℝ) : IntegrableOn (fun _ => c) (m.cell i) volume :=
    integrableOn_const measure_Ico_lt_top.ne
  have h' := ae_restrict_of_ae (s := m.cell i) h
  have hl := setIntegral_mono_ae_restrict (hi a) fi (h'.mono fun _ hx => hx.1)
  have hr := setIntegral_mono_ae_restrict fi (hi b) (h'.mono fun _ hx => hx.2)
  rw [setIntegral_const, smul_eq_mul, m.cell_mass, mul_comm] at hl hr
  exact ⟨(le_div_iff₀ m.spacing).mpr hl, (div_le_iff₀ m.spacing).mpr hr⟩

def lower (u : ℤ → ℝ) := sInf (Set.range u)
def upper (u : ℤ → ℝ) := sSup (Set.range u)

lemma between_extrema (hu : ∀ i, u i ∈ Icc a b) (i : ℤ) :
    u i ∈ Icc (lower u) (upper u) := by
  have lo : BddBelow (Set.range u) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (hu j).1
  have hi : BddAbove (Set.range u) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (hu j).2
  exact ⟨csInf_le lo (Set.mem_range_self _), le_csSup hi (Set.mem_range_self _)⟩

/-- Lemma 3.1 for any bounded sequence of initial cell values. -/
theorem rangeAndVariation (hu : ∀ i, u i ∈ Icc a b)
    (H : Admissible g (lower u) (upper u)) (hc : m.CFL g (lower u) (upper u)) (n : ℕ) :
    let U := (m.forward g)^[n] u
    (∀ i, lower u ≤ U i ∧ U i ≤ upper u) ∧
    variation U ≤ variation u ∧
    variation (m.forward g U) ≤ variation U ∧
    (∀ i j, 0 ≤ deriv (fun z => m.forward g (Function.update U j z) i) (U j)) := by
  obtain ⟨bound,tv⟩ := evolution H hc (between_extrema hu) n
  exact ⟨bound, tv, variation_step H hc bound, partial_nonneg H hc bound⟩

-- claim: T2-result-4@1
/-- Start with the actual cell integrals in (3.4). The CFL condition uses
the square of the initial cell range. No mesh refinement or convergence
of approximate solutions is asserted. -/
theorem cellAverages {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h : ∀ᵐ x, f x ∈ Icc a b)
    (H : Admissible g (lower (m.initial f)) (upper (m.initial f)))
    (hc : m.CFL g (lower (m.initial f)) (upper (m.initial f))) (n : ℕ) :
    let U := (m.forward g)^[n] (m.initial f)
    (∀ i, lower (m.initial f) ≤ U i ∧ U i ≤ upper (m.initial f)) ∧
    variation U ≤ variation (m.initial f) ∧
    variation (m.forward g U) ≤ variation U ∧
    (∀ i j, 0 ≤ deriv (fun z => m.forward g (Function.update U j z) i) (U j)) :=
  rangeAndVariation (m.initial_range hf h) H hc n

#print axioms rangeAndVariation
#print axioms cellAverages
#print axioms variation_step
#print axioms initial_range

end Mesh
end NonLocalLib.Application.T2.Quadrature
