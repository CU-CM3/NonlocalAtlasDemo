module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
public import NonLocalLib.Kernel.ProfileCompact
public import NonLocalLib.Kernel.ProfileRayleigh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Attaining the upper bound for a compact gain operator
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {v w : Lp ℝ 2 μ} {b : ℝ}
open RayleighFlow

variable {r : ℝ}

def Upper (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (r : ℝ) :=
  ∀ y, ⟪y,A y⟫ ≤ r*‖y‖^2

omit [IsFiniteMeasure μ] in
theorem Upper.null (h : Upper A r) (hs : Symmetric A)
    (hv : r*‖v‖^2 ≤ ⟪v,A v⟫) : A v = r • v := by
  have he (x : Lp ℝ 2 μ) : ⟪x,shift A (-r) x⟫ = ⟪x,A x⟫ - r*‖x‖^2 := by
    change ⟪x,A x + (-r) • x⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,neg_mul,sub_eq_add_neg]
  have hn : ∀ x, ⟪x,shift A (-r) x⟫ ≤ 0 := fun x => (he x).trans_le (sub_nonpos.mpr (h x))
  have hh := negative_null (D:=shift A (-r)) (shifted_symm hs (-r)) hn
    (x:=v) ((sub_nonneg.mpr hv).trans_eq (he v).symm)
  change A v + (-r) • v = 0 at hh
  rwa [neg_smul,← sub_eq_add_neg,sub_eq_zero] at hh

theorem Gain.attain (hg : Gain k A) (hs : Symmetric A)
    (h : Upper A r) (hr : 0 < r) {u : ℕ → Lp ℝ 2 μ}
    (hu : ∀ n, ‖u n‖ = 1) (ht : Tendsto (fun n => ⟪u n,A (u n)⟫) atTop (𝓝 r)) :
    ∃ w, w ≠ 0 ∧ A w = r • w := by
  obtain ⟨w,φ,hφ,hw,he⟩ := SequenceSpan.weak_subsequence u (fun n => (hu n).le)
  have hc := hg.compact (u:=u ∘ φ) (fun n => (hu (φ n)).le) hw he
  have h0 : Tendsto (fun n => ⟪u (φ n),A (u (φ n)) - A w⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hc)
    simpa only [hu,one_mul,Function.comp_apply] using
      norm_inner_le_norm (𝕜:=ℝ) (u (φ n)) (A (u (φ n)) - A w)
  have hlim := h0.add (he (A w))
  simp only [inner_sub_right,sub_add_cancel,zero_add] at hlim
  have heq := tendsto_nhds_unique (ht.comp hφ.tendsto_atTop) hlim
  refine ⟨w,?_,h.null hs ?_⟩
  · intro hz
    rw [hz,inner_zero_left] at heq
    exact hr.ne heq.symm
  rw [← heq]
  exact mul_le_of_le_one_right hr.le (pow_le_one₀ (norm_nonneg _) hw)

end NonLocalLib.Kernel.ProfileFlow
