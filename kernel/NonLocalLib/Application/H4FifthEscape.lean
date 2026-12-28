module

public import NonLocalLib.Application.H4FifthSineFourth
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Almost sure escape of Brownian paths from a bounded interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real ProbabilityTheory
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω × ℝ → ℝ} {M s : ℝ}

theorem spread (c : ℝ) :
    (gaussianReal 0 2).map (c * ·) = gaussianReal 0 (2*c^2).toNNReal := by
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp
  ring

omit [IsProbabilityMeasure P] in
theorem escape (hM : 0 < M) (hx : Measurable X)
    (hn : ∀ r, 0 ≤ r → P.map (increment X 0 r) = gaussianReal 0 (2*r).toNNReal) :
    ∀ᵐ ω ∂P, ∃ r, 0 ≤ r ∧ X (ω,r) ∉ Ioo 0 M := by
  rw [ae_iff]
  by_contra hne
  have hp := pos_iff_ne_zero.mpr hne
  let A := {ω | ¬ ∃ r, 0 ≤ r ∧ X (ω,r) ∉ Ioo 0 M}
  have hs : gaussianReal 0 2 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 (by norm_num : (2:ℝ≥0) ≠ 0) (measure_singleton _)
  obtain ⟨U,hU,ho,hu⟩ := Set.exists_isOpen_lt_of_lt ({0} : Set ℝ) (P A) (hs.trans_lt hp)
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho 0 (hU (mem_singleton 0))
  let c := M/δ
  have hc : 0 < c := div_pos hM hδ
  have hi : Measurable (increment X 0 (c^2)) :=
    (hx.comp (measurable_id.prodMk measurable_const)).sub
      (hx.comp (measurable_id.prodMk measurable_const))
  have ha : P A ≤ P.map (increment X 0 (c^2)) (Ioo (-M) M) := by
    rw [Measure.map_apply hi measurableSet_Ioo]
    apply measure_mono
    intro ω hω
    have hw (r : ℝ) (hr : 0 ≤ r) : X (ω,r) ∈ Ioo 0 M := by
      by_contra hh
      exact hω ⟨r,hr,hh⟩
    have h₀ := hw 0 le_rfl
    have ht := hw (c^2) (sq_nonneg _)
    change -M < X (ω,c^2)-X (ω,0) ∧ X (ω,c^2)-X (ω,0) < M
    constructor <;> linarith [h₀.1,h₀.2,ht.1,ht.2]
  rw [hn _ (sq_nonneg _),← spread,Measure.map_apply
    (show Measurable (fun x : ℝ => c*x) from measurable_const.mul measurable_id) measurableSet_Ioo] at ha
  apply hu.not_ge
  refine ha.trans (measure_mono ?_)
  intro x hh
  apply hd
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  change -M < c*x ∧ c*x < M at hh
  have he : c*δ = M := div_mul_cancel₀ _ hδ.ne'
  constructor
  · exact (mul_lt_mul_iff_of_pos_left hc).mp (by rw [mul_neg,he]; exact hh.1)
  exact (mul_lt_mul_iff_of_pos_left hc).mp (by rw [he]; exact hh.2)

#print axioms escape

end Stop

end NonLocalLib.Application.H4.Fifth
