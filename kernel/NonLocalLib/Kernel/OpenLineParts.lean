module
public import NonLocalLib.Kernel.LocalConstantTest
public import NonLocalLib.Kernel.CountableFibers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional derivative of a sum of primitives with arbitrary local constants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {r w f g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]

theorem open_parts (hf : Integrable f μ) (q : Test U) :
    (∫ x, cumulative μ f x * q.d x) = -(∫ y, f y * q.φ y ∂μ) := by
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport q.φ) from q.compact).bddBelow
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport q.φ) from q.compact).bddAbove
  exact parts hf (show Test (Icc a b) from
    ⟨q.φ,q.d,q.deriv,q.continuous,q.compact,fun _ hx => ⟨ha hx,hb hx⟩⟩)

theorem parts_pair (ho : IsOpen U) (hf : Integrable f μ) (hg : Integrable g ν)
    (h : ∀ x ∈ U, ∃ b : ℝ, ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ),
      w t = cumulative μ f t + cumulative ν g t + b) (q : Test U) :
    (∫ t in U, w t * q.d t) =
      -((∫ t, f t * q.φ t ∂μ) + ∫ t, g t * q.φ t ∂ν) := by
  let R := fun t => w t - (cumulative μ f t + cumulative ν g t)
  have hr : ∀ x ∈ U, ∃ b : ℝ, ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), R t = b := by
    intro x hx
    obtain ⟨b,hb⟩ := h x hx
    refine ⟨b,hb.mono fun t ht => ?_⟩
    exact sub_eq_iff_eq_add.mpr (ht.trans (add_comm _ _))
  obtain ⟨hi,he⟩ := local_constant_test ho hr q
  have hd := q.continuous.integrable_of_hasCompactSupport (μ:=volume)
    ((test_deriv q) ▸ q.compact.deriv : HasCompactSupport q.d)
  have hu := (half_pair hf hd).1
  have hv := (half_pair hg hd).1
  have hp : (∫ t in U, w t * q.d t) =
      ∫ t, (cumulative μ f t * q.d t + cumulative ν g t * q.d t) + R t * q.d t := by
    rw [← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      unfold R
      ring
    rw [indicator_of_notMem ht,(off_pair q (fun hs => ht (q.inside hs))).2]
    simp
  have hi' : Integrable (fun t => cumulative μ f t * q.d t + cumulative ν g t * q.d t) volume := hu.add hv
  rw [hp, integral_add hi' hi,he, add_zero,integral_add hu hv,
    open_parts hf q,open_parts hg q]
  ring

theorem SpecialLine.parts (h : SpecialLine U S w f g) (q : Test U) :
    (∫ t in U, w t * q.d t) =
      -((∫ t, f t * q.φ t) + ∫ t in S, g t * q.φ t ∂Measure.count) := by
  let : SigmaFinite (Measure.count.restrict S) := counting_finite h.countable
  exact parts_pair h.domain h.volume h.surface h.primitive q

theorem SpecialLine.bound (h : SpecialLine U S w f g)
    (q : Test U) (hq : ∀ t, |q.φ t| ≤ 1) :
    |∫ t in U, w t * q.d t| ≤ lineVariation S f g := by
  rw [h.parts q,abs_neg,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  have hb {k : ℝ → ℝ} {m : Measure ℝ} (hi : Integrable k m) :
      ‖∫ t, k t * q.φ t ∂m‖ ≤ ∫ t, ‖k t‖ ∂m := by
    apply norm_integral_le_of_norm_le hi.norm
    filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs (q.φ t)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hq _)
  exact add_le_add (hb h.volume) (hb h.surface)

#print axioms open_parts
#print axioms parts_pair
#print axioms SpecialLine.parts
#print axioms SpecialLine.bound

end NonLocalLib.Kernel.Slicing
