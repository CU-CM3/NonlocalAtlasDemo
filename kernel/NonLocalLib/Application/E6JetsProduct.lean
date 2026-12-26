module

public import NonLocalLib.Application.E6JetsSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Compactly supported separated profiles of arbitrary width
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module E6Continue.Layer
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

def tensor (z : Atom E) (x : E × ℝ) := z.2.val x.1 * z.1.val x.2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tensor_diff (z : Atom E) : ContDiff ℝ 1 (tensor z) :=
  ((z.2.property.1.of_le (by simp)).comp contDiff_fst).mul (z.1.smooth.comp contDiff_snd)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tensor_support (z : Atom E) :
    Function.support (tensor z) ⊆ Function.support z.2.val ×ˢ Function.support z.1.val := by
  intro x hx
  exact ⟨left_ne_zero_of_mul hx,right_ne_zero_of_mul hx⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tensor_compact (z : Atom E) : HasCompactSupport (tensor z) :=
  IsCompact.of_isClosed_subset (z.2.property.2.prod z.1.compact) (isClosed_tsupport _) (by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro x hx
    exact ⟨subset_tsupport _ (tensor_support z hx).1,subset_tsupport _ (tensor_support z hx).2⟩)

def ballBump (X : Type*) [NormedAddCommGroup X] {d : ℝ} (hd : 0 < d) :
    ContDiffBump (0:X) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩

theorem product (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (hr : 0 < r) :
    ∃ z : Atom E, ContDiff ℝ ∞ z.1.val ∧ (∀ x, 0 ≤ tensor z x) ∧ (∫ x, tensor z x) = 1 ∧
      Function.support (tensor z) ⊆ Metric.ball 0 r := by
  let a := ballBump E hr
  let b := ballBump ℝ hr
  let z : Atom E := (⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed⟩,
    ⟨a.normed volume,a.contDiff_normed,a.hasCompactSupport_normed⟩)
  refine ⟨z,b.contDiff_normed,fun x => mul_nonneg (a.nonneg_normed _) (b.nonneg_normed _),?_,?_⟩
  · change (∫ x : E × ℝ, a.normed volume x.1 * b.normed volume x.2
      ∂(volume.prod volume)) = 1
    rw [integral_prod_mul,a.integral_normed,b.integral_normed,one_mul]
  exact (tensor_support z).trans (by
    change Function.support (a.normed volume) ×ˢ Function.support (b.normed volume) ⊆ _
    rw [a.support_normed_eq,b.support_normed_eq]
    intro x hx
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hx.1 hx.2)

#print axioms product

end Jets

end NonLocalLib.Application.E6Continue
