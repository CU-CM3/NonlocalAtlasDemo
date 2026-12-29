module
public import NonLocalLib.Kernel.LocalAeConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Componentwise constants vanish against compactly supported differentiated tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {r w f g : ℝ → ℝ}

theorem off_pair (q : Test U) {x : ℝ} (hx : x ∉ tsupport q.φ) :
    q.φ x = 0 ∧ q.d x = 0 := by
  refine ⟨by_contra fun h => hx (q.support h),?_⟩
  rw [← test_deriv q]
  exact by_contra fun h => hx (tsupport_deriv_subset (subset_closure
    (show x ∈ Function.support (deriv q.φ) from h)))

theorem local_constant_test (ho : IsOpen U)
    (h : ∀ x ∈ U, ∃ b : ℝ, ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), r t = b)
    (q : Test U) :
    Integrable (fun x => r x * q.d x) volume ∧ (∫ x, r x * q.d x) = 0 := by
  obtain ⟨c,hc,hr⟩ := local_constants ho h
  have hp (x : ℝ) : ∀ᶠ t in 𝓝 x,
      c t * q.φ t = c x * q.φ t ∧ c t * q.d t = c x * q.d t := by
    by_cases hx : x ∈ U
    · filter_upwards [hc x hx] with t ht
      rw [ht]
      exact ⟨rfl,rfl⟩
    filter_upwards [(isClosed_tsupport q.φ).isOpen_compl.mem_nhds
      (show x ∉ tsupport q.φ from fun h' => hx (q.inside h'))] with t ht
    simp [(off_pair q ht).1,(off_pair q ht).2]
  have hd (x : ℝ) : HasDerivAt (fun t => c t * q.φ t) (c x * q.d x) x :=
    (EventuallyEq.hasDerivAt_iff ((hp x).mono fun _ e => e.1)).mpr
      ((q.deriv x).const_mul (c x))
  have hu : Continuous (fun t => c t * q.d t) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuous_const.mul q.continuous).continuousAt.congr
        ((hp x).mono fun _ e => e.2.symm)
  have hi : Integrable (fun t => c t * q.d t) volume :=
    hu.integrable_of_hasCompactSupport
      (((test_deriv q) ▸ q.compact.deriv : HasCompactSupport q.d).mul_left (f := c))
  have he : (fun t => r t * q.d t) =ᵐ[volume] (fun t => c t * q.d t) := by
    apply local_full_global
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [hr x hx,(hc x hx).filter_mono inf_le_left] with t ht hz
      rw [ht,hz]
    filter_upwards [Eventually.filter_mono inf_le_left
      ((isClosed_tsupport q.φ).isOpen_compl.mem_nhds
        (show x ∉ tsupport q.φ from fun h' => hx (q.inside h')))] with t ht
    simp [(off_pair q ht).2]
  refine ⟨hi.congr he.symm,?_⟩
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport q.φ) from q.compact).bddBelow
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport q.φ) from q.compact).bddAbove
  have hl : Tendsto (fun t => c t * q.φ t) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot a] with t ht
    simp [(off_pair q (show t ∉ tsupport q.φ from fun h' => ht.not_ge (ha h'))).1]
  have ht : Tendsto (fun t => c t * q.φ t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop b] with t hh
    simp [(off_pair q (show t ∉ tsupport q.φ from fun h' => hh.not_ge (hb h'))).1]
  rw [integral_congr_ae he,integral_of_hasDerivAt_of_tendsto hd hi hl ht,sub_zero]

#print axioms off_pair
#print axioms local_constant_test

end NonLocalLib.Kernel.Slicing
