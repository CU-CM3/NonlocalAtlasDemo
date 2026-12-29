module
public import NonLocalLib.Kernel.LineRemainder
public import NonLocalLib.Kernel.PrimitiveJump
public import NonLocalLib.Kernel.CountableTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous testing outside a common null set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

theorem probes (a b : ℝ) :
    ∃ S : Set (Test (Icc a b)), S.Countable ∧
      ∀ {μ : Measure ℝ} [SFinite μ] {w f g : ℝ → ℝ}, Integrable w volume →
      Integrable f volume → Integrable g μ →
      (∀ q ∈ S, testsAs w f μ g q) → ∀ t ∈ Ioo a b, represented w f μ g a b := by
  obtain ⟨S,hs,ha⟩ := test_approximation a b
  refine ⟨S,hs,?_⟩
  intro μ _ w f g hw hf hg hq t ht
  have hi := remainder_integrable hw hf hg a b
  have hz : ∀ q : Test (Icc a b), (∫ x in Ioo a b, remainder w f μ g x * q.d x) = 0 := by
    intro q
    obtain ⟨p,hp,hl⟩ := ha q
    exact test_density hi q p hl fun i => remainder_zero hw hf hg _ (hq _ (hp i))
  have hc : ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), remainder w f μ g x = c := by
    apply constant_of_tests ht hi
    intro v hv h0 hm
    obtain ⟨q,he,_⟩ := compact_primitive (Subset.refl (Icc a b)) hv h0 (by
      rw [intervalIntegral.integral_of_le (ht.1.trans ht.2).le,integral_Ioc_eq_integral_Ioo,hm])
    rw [← he]
    exact hz q
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,?_⟩
  filter_upwards [hc] with x hx
  unfold remainder at hx
  linarith

#print axioms probes

end NonLocalLib.Kernel.Slicing
