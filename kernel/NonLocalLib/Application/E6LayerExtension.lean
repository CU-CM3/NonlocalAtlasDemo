module

public import NonLocalLib.Application.E6LayerCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The weighted harmonic extension in physical coordinates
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

theorem lifting_in (V : Sobolev E hσ) : lift E hσ V ∈ Chart E hσ := by
  have hi : Submodule.span ℝ {z : Space E | ∃ p f, z = mode hσ p f} ≤ Chart E hσ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,f,rfl⟩
    apply Submodule.le_topologicalClosure (LinearMap.range (pairSum E hσ))
    exact ⟨_,pair_one (p,f)⟩
  exact closure_minimal hi (show IsClosed (Chart E hσ : Set (Space E)) from isClosed_closure)
    (lift_mem V)

def extension (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : Sobolev E hσ →L[ℝ] Dir E hσ :=
  (coordinates E hσ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lift E hσ).codRestrict (Chart E hσ) lifting_in)

theorem coordinates_extension (W : Sobolev E hσ) :
    (coordinates E hσ (extension E hσ W)).val = lift E hσ W := by
  change (coordinates E hσ ((coordinates E hσ).symm _)).val = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem extend_pair (V W : Sobolev E hσ) :
    ⟪extension E hσ V,extension E hσ W⟫ = Column.cost hσ * ⟪V,W⟫ := by
  rw [← (coordinates E hσ).inner_map_map]
  change ⟪(coordinates E hσ (extension E hσ V)).val,
    (coordinates E hσ (extension E hσ W)).val⟫ = _
  rw [coordinates_extension,coordinates_extension,energy]

theorem paired_sum (V : Sobolev E hσ) (a : SumTest E) :
    ⟪extension E hσ V,intoClosure (realSum E hσ) a⟫ =
      Column.cost hσ * ⟪V,intoClosure (fourierMap E hσ) (traceSum E a)⟫ := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,inner_add_right,inner_add_right,ha,hb,mul_add]
  | single z r =>
    have h : Finsupp.single z r = r • Finsupp.single z (1:ℝ) := by simp
    rw [h,map_smul,map_smul,map_smul]
    rw [real_inner_smul_right (extension E hσ V) _ r,real_inner_smul_right V _ r]
    rw [mul_left_comm (Column.cost hσ)]
    congr 1
    rw [← (coordinates E hσ).inner_map_map,coordinates_sum]
    change ⟪(coordinates E hσ (extension E hσ V)).val,pairSum E hσ (Finsupp.single z 1)⟫ = _
    rw [coordinates_extension,pair_one,trace_one,map_smul,← on_test]
    exact mode_trace hσ z.1 z.2 V

#print axioms paired_sum
#print axioms extend_pair

end Layer

end NonLocalLib.Application.E6Continue
