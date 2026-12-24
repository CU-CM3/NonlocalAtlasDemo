module

public import NonLocalLib.Application.S15GreenMinor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · Spreading positivity over the torus

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

A neighbourhood of the identity on which a convolution is positive
expands under further convolution to an open and closed subset.
Connectedness and compactness give a uniform positive lower bound.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarMinor : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

def layer : ℕ → Field d
  | 0 => k.minor
  | n+1 =>
    ⟨mix k.minor (layer n), mix_continuous (field_integrable _) (layer n).continuous⟩

lemma layer_nonneg (n : ℕ) (x : Cell d) : 0 ≤ k.layer n x := by
  induction n generalizing x with
  | zero => exact k.minor_nonneg x
  | succ n ih => exact mix_nonneg k.minor_nonneg ih x

lemma reach (n : ℕ) {x y : Cell d} (hx : 0 < k.minor (x-y)) (hy : 0 < k.layer n y) :
    0 < k.layer (n+1) x := by
  have hc : Continuous (fun t => k.minor t * k.layer n (x-t)) :=
    k.minor.continuous.mul ((k.layer n).continuous.comp (continuous_const.sub continuous_id))
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _)
    (fun t => mul_nonneg (k.minor_nonneg t) (k.layer_nonneg n _)) (x := x-y) ?_
  rw [sub_sub_cancel]
  exact (mul_pos hx hy).ne'

lemma cover : ∃ n, ∀ x, 0 < k.layer n x := by
  let U (n : ℕ) := {x | 0 < k.layer n x}
  have ho (n : ℕ) : IsOpen (U n) := isOpen_lt continuous_const (k.layer n).continuous
  have hm : Monotone U := by
    refine monotone_nat_of_le_succ (fun n x hx => ?_)
    exact k.reach n (y := x) (by simpa using k.minor_pos) hx
  have hc : IsClosed (⋃ n, U n) := by
    refine closure_eq_iff_isClosed.mp (Subset.antisymm ?_ subset_closure)
    intro x hx
    have hp : IsOpen {y | 0 < k.minor (x-y)} :=
      isOpen_lt continuous_const (k.minor.continuous.comp (continuous_const.sub continuous_id))
    obtain ⟨y, hy, h⟩ := mem_closure_iff.mp hx _ hp (by simpa using k.minor_pos)
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n+1, k.reach n hy hn⟩
  have hg : (⋃ n, U n) = univ :=
    IsClopen.eq_univ ⟨hc, isOpen_iUnion ho⟩ ⟨0, mem_iUnion.mpr ⟨0, k.minor_pos⟩⟩
  obtain ⟨n, h⟩ := isCompact_univ.elim_directed_cover U ho (by rw [hg]) hm.directed_le
  exact ⟨n, fun x => h (mem_univ x)⟩

def iterate : ℕ → Field d →L[ℝ] Field d
  | 0 => ContinuousLinearMap.id ℝ (Field d)
  | n+1 => k.step.comp (iterate n)

@[simp] lemma iterate_zero (f : Field d) : k.iterate 0 f = f := rfl
lemma iterate_succ (n : ℕ) (f : Field d) :
    k.iterate (n+1) f = k.step (k.iterate n f) := rfl

lemma iterate_add (m n : ℕ) (f : Field d) :
    k.iterate (m+n) f = k.iterate m (k.iterate n f) := by
  induction m with
  | zero => rw [zero_add, iterate_zero]
  | succ m ih => rw [Nat.succ_add, iterate_succ, ih, iterate_succ]

lemma iterate_step (n : ℕ) (f : Field d) :
    k.iterate n (k.step f) = k.iterate (n+1) f :=
  (k.iterate_add n 1 f).symm

@[simp] lemma iterate_constant (n : ℕ) (c : ℝ) : k.iterate n (constant c) = constant c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, step_constant]

@[simp] lemma average_iterate (n : ℕ) (f : Field d) :
    average (k.iterate n f) = average f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, average_step, ih]

lemma layer_le (n : ℕ) {f : Field d} (hf : ∀ x, 0 ≤ f x) (x : Cell d) :
    mix (k.layer n) f x ≤ k.iterate (2*(n+1)) f x := by
  induction n generalizing x with
  | zero => exact k.minor_le hf x
  | succ n ih =>
    let g : Field d := ⟨mix (k.layer n) f, mix_continuous (field_integrable _) f.continuous⟩
    have hg : ∀ x, 0 ≤ g x := mix_nonneg (k.layer_nonneg n) hf
    have hl : ∀ x, k.step g x ≤ k.step (k.iterate (2*(n+1)) f) x := k.step_mono ih
    change mix (mix k.minor (k.layer n)) f x ≤ _
    rw [mix_assoc (field_integrable _) (field_integrable _), Nat.mul_add 2 (n+1) 1,
      Nat.mul_one, iterate_succ, iterate_succ]
    exact (k.minor_le hg x).trans (k.step_mono hl x)

/-- Some fixed block of averages dominates a positive multiple of
the uniform average on every nonnegative continuous input. -/
theorem uniform_lower :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ 0 < b ∧ b < 1 ∧
      ∀ f : Field d, (∀ t, 0 ≤ f t) → ∀ x, b * average f ≤ k.iterate N f x := by
  obtain ⟨n, hn⟩ := k.cover
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (k.layer n).continuous.continuousOn
  let b := min (k.layer n z) (1/2)
  refine ⟨2*(n+1), b, by omega, lt_min (hn _) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro f hf x
  refine le_trans ?_ (k.layer_le n hf x)
  have h : Integrable (fun t => f (x-t)) (law d) :=
    (f.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ t, b * f (x-t) ∂law d) = b * average f := by
    rw [integral_const_mul, integral_sub_left_eq_self]
    rfl
  rw [← he]
  exact integral_mono (h.const_mul b)
    (mix_integrable (field_integrable _) f.continuous x)
    (fun t => mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hz (mem_univ t))) (hf _))

#print axioms cover
#print axioms uniform_lower

end Kernel
end NonLocalLib.Application.S15.Periodic
