module
public import NonLocalLib.Application.AmbientOrderZero
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Radon measures on the open set and boundary-free testing
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open CompactlySupportedContinuousMap NonLocalLib.Application.C10.SignedRiesz
open scoped CompactlySupported
variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] {U : Set X} {L : (X → ℝ) → ℝ} {C : ℝ}

/-- Two positive measures representing a signed derivative. The bound is
on their combined mass. Neither charges the exterior or the boundary. -/
structure Charges (U : Set X) (C : ℝ) where
  pos : Measure X
  neg : Measure X
  budget : (pos + neg) univ ≤ ENNReal.ofReal C
  inside : (pos + neg) Uᶜ = 0

variable [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in

theorem joint_mass (P N : C_c(X,ℝ) →ₚ[ℝ] ℝ) (C : ℝ)
    (h : ∀ f : C_c(X,ℝ), (∀ x, f x ≤ 1) → P f + N f ≤ C) :
    (RealRMK.rieszMeasure P + RealRMK.rieszMeasure N) univ ≤ ENNReal.ofReal C := by
  let : Nonempty {A : Set X // IsCompact A} := ⟨⟨∅,isCompact_empty⟩⟩
  have sup (μ : Measure X) [μ.Regular] :
      μ univ = ⨆ A : {A : Set X // IsCompact A}, μ A.val := by
    apply le_antisymm
    · rw [isOpen_univ.measure_eq_iSup_isCompact]
      exact iSup_le fun K => iSup_le fun _ => iSup_le fun hK =>
        le_iSup (fun T : {A : Set X // IsCompact A} => μ T.val) ⟨K,hK⟩
    exact iSup_le fun K => measure_mono (subset_univ K.val)
  rw [_root_.add_apply,sup (RealRMK.rieszMeasure P),sup (RealRMK.rieszMeasure N),
    ENNReal.iSup_add]
  refine iSup_le fun ⟨A,hA⟩ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun ⟨B,hB⟩ => ?_
  let K := A ∪ B
  have hK := hA.union hB
  obtain ⟨g,hg,_,hc,hg'⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (disjoint_empty K)
  let f : C_c(X,ℝ) := ⟨g,hc⟩
  have h0 : 0 ≤ f := fun x => (hg' x).1
  have he : ∀ x ∈ K, f x = 1 := fun x hx => hg hx
  refine (add_le_add (measure_mono (subset_union_left (s:=A) (t:=B)))
    (measure_mono (subset_union_right (s:=A) (t:=B)))).trans ?_
  refine (add_le_add (RealRMK.rieszMeasure_le_of_eq_one P (f:=f) h0 hK he)
    (RealRMK.rieszMeasure_le_of_eq_one N (f:=f) h0 hK he)).trans ?_
  rw [← ENNReal.ofReal_add (P.map_nonneg h0) (N.map_nonneg h0)]
  exact ENNReal.ofReal_le_ofReal (h f fun x => (hg' x).2)

/-- Riesz representation for the test cost, without any regularity
hypothesis on the boundary. We restrict only after extending. -/
theorem Cost.represent (a : Cost U L C) (hu : MeasurableSet U) :
    ∃ m : Charges U C, ∀ φ, TestOn U φ →
      L φ = (∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg := by
  obtain ⟨G,he,hg,hp⟩ := a.extendPair
  let P : C_c(X,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (G.comp (LinearMap.inl _ _ _)) (fun f hf => hp (f,0) ⟨hf,le_rfl⟩)
  let N : C_c(X,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (G.comp (LinearMap.inr _ _ _)) (fun f hf => hp (0,f) ⟨le_rfl,hf⟩)
  have hPN := joint_mass P N C (by
    intro f hf
    change G (f,0) + G (0,f) ≤ C
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact (hg _).trans (mul_le_of_le_one_right a.nonnegative
      (heightLe (f,f) zero_le_one hf hf)))
  let μ := RealRMK.rieszMeasure P
  let ν := RealRMK.rieszMeasure N
  have hm : (μ.restrict U + ν.restrict U) univ ≤ ENNReal.ofReal C := by
    rw [← Measure.restrict_add,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans hPN
  have hz : (μ.restrict U + ν.restrict U) Uᶜ = 0 := by
    rw [← Measure.restrict_add,Measure.restrict_apply hu.compl,compl_inter_self,measure_empty]
  refine ⟨⟨μ.restrict U,ν.restrict U,hm,hz⟩,?_⟩
  intro φ hφ
  have hh (x : X) (hx : x ∉ U) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hφ.inside x) hx)
  change L φ = (∫ x in U, φ x ∂μ) - ∫ x in U, φ x ∂ν
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hh,
    setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  let f : C_c(X,ℝ) := ⟨⟨φ,hφ.diff.continuous⟩,hφ.compact⟩
  change L f = (∫ x, f x ∂RealRMK.rieszMeasure P) - ∫ x, f x ∂RealRMK.rieszMeasure N
  rw [RealRMK.integral_rieszMeasure,RealRMK.integral_rieszMeasure,← he f hφ]
  change G (f,-f) = G (f,0) - G (0,f)
  rw [← map_sub]
  simp

#print axioms joint_mass
#print axioms Cost.represent

end NonLocalLib.Application.BoundedTest
