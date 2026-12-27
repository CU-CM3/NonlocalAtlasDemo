module

public import NonLocalLib.Application.I3MomentVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Justified differentiation under the integral for all radial orders above dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

theorem variation_bound (hu : Gap u Ω) (hx : x ∈ Ω) (v : X) (hd : (n:ℝ) < d-k) :
    ∃ M : X → ℝ, Integrable M ∧ ∀ᶠ t in 𝓝 (0:ℝ), ray x v t ∈ Ω ∧
      ∀ y, ‖variation u d k v (ray x v t) y‖ ≤ M y := by
  obtain ⟨F,hF,hf⟩ := dominate hu hx v (order_next hd)
  obtain ⟨G,hG,hg⟩ := dominate hu hx v (order_prev hd)
  refine ⟨_,(hF.const_mul ‖d‖).add (hG.const_mul ‖(k:ℝ)*‖v‖^2‖),?_⟩
  have ht := ray_lim x v
  filter_upwards [ht.eventually hf,ht.eventually hg,ht.eventually (hu.op.mem_nhds hx)]
    with t h₁ h₂ h₃
  refine ⟨h₃,fun y => ?_⟩
  unfold variation
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ y) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h₂ y) (norm_nonneg _))

theorem derivative (hu : Gap u Ω) (hx : x ∈ Ω) (v : X) (hd : (n:ℝ) < d-k) :
    HasDerivAt (fun t : ℝ => moment u d k v (ray x v t))
      (d * moment u (d+2) (k+1) v x - (k:ℝ)*‖v‖^2 * moment u d (k-1) v x) 0 := by
  obtain ⟨M,hM,hS⟩ := variation_bound hu hx v hd
  let S := {t | ray x v t ∈ Ω ∧ ∀ y, ‖variation u d k v (ray x v t) y‖ ≤ M y}
  have hn : S ∈ 𝓝 (0:ℝ) := hS
  rw [← vary_integral hu hx v hd]
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=fun t => term u d k v (ray x v t))
    (F':=fun t => variation u d k v (ray x v t)) hn
    (Eventually.of_forall fun t => (term_meas hu.cont _ _ _ _).aestronglyMeasurable)
    (by rw [ray_zero];exact term_int hu hx v hd)
    (by
      unfold variation
      exact ((measurable_const.mul (term_meas hu.cont _ _ _ _)).sub
        (measurable_const.mul (term_meas hu.cont _ _ _ _))).aestronglyMeasurable)
    (ae_of_all _ (fun y _ ht => ht.2 y)) hM
    (ae_of_all _ (fun y _ ht => term_deriv hu d k y ht.1))
  simpa only [ray_zero,moment] using hh.2

end NonLocalLib.Application.I3.Moment
