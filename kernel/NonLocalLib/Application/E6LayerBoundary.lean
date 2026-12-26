module

public import NonLocalLib.Application.E6LayerExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The energy trace defined by limits of compact separated fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Layer

open E5Harmonic Column Spectral Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {p q : Height} {ξ : E}

open E5Physical

def Boundary (Z : Dir E hσ) (W : Sobolev E hσ) :=
  ∃ a : ℕ → SumTest E,
    Tendsto (fun n => intoClosure (realSum E hσ) (a n)) atTop (𝓝 Z) ∧
    Tendsto (fun n => intoClosure (fourierMap E hσ) (traceSum E (a n))) atTop (𝓝 W)

theorem half_space (V : Sobolev E hσ) {Z : Dir E hσ} {W : Sobolev E hσ} (h : Boundary Z W) :
    ⟪extension E hσ V,Z⟫ = Column.cost hσ * ⟪V,W⟫ := by
  obtain ⟨a,h₁,h₂⟩ := h
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := extension E hσ V)).inner (𝕜 := ℝ) h₁)
  exact ((tendsto_const_nhds.inner (𝕜 := ℝ) h₂).const_mul (Column.cost hσ)).congr'
    (Eventually.of_forall fun n => (paired_sum V (a n)).symm)

theorem lift_bound (W : Sobolev E hσ) (a : SumTest E) :
    Real.sqrt (Column.cost hσ) * ‖intoClosure (fourierMap E hσ) (traceSum E a) - W‖ ≤
      ‖intoClosure (realSum E hσ) a - extension E hσ W‖ := by
  let V := intoClosure (fourierMap E hσ) (traceSum E a) - W
  let X := extension E hσ V
  have hp : ‖X‖^2 = Column.cost hσ * ‖V‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq V]
    exact extend_pair V V
  have hn : Real.sqrt (Column.cost hσ) * ‖V‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (cost_pos hσ).le,hp]
  rw [hn]
  by_cases he : ‖X‖ = 0
  · rw [he];exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg X) (Ne.symm he))
  rw [← sq,hp,← real_inner_self_eq_norm_sq V]
  apply le_trans _ (real_inner_le_norm _ _)
  rw [inner_sub_right X,paired_sum V,extend_pair V W,← mul_sub]
  exact le_of_eq (congrArg (Column.cost hσ * ·) (inner_sub_right V _ _))

theorem trace_extension (V : Sobolev E hσ) :
    Boundary (extension E hσ V) V := by
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_seq_limit.mp (dense_image (realSum E hσ) (extension E hσ V))
  choose a ha' using hq
  have ha : Tendsto (fun n => intoClosure (realSum E hσ) (a n)) atTop (𝓝 (extension E hσ V)) :=
    hq'.congr' (Eventually.of_forall fun n => (ha' n).symm)
  refine ⟨a,ha,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp := Real.sqrt_pos.mpr (cost_pos hσ)
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp ha).div_const (Real.sqrt (Column.cost hσ))
  rw [zero_div] at he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
  rw [le_div_iff₀ hp,mul_comm]
  exact lift_bound V _

#print axioms trace_extension
#print axioms half_space

end Layer

end NonLocalLib.Application.E6Continue
