module

public import NonLocalLib.Application.H7SideMixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Local domination of reciprocal memory integrands
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
variable {j s : ℝ} {x y : ℂ} {μ : Measure ℝ}

theorem reciprocal_bound (h : Cone d j x) (hj : |j| = 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hs : 0 < s) (hxy : ‖x-y‖ < ‖x‖/6) :
    ‖(y+(s:ℂ))⁻¹‖ ≤ 2*‖(x+(s:ℂ))⁻¹‖ := by
  have hb := h.norm_move hj hd hd' hs.le
  have he := norm_sub_norm_le (x+(s:ℂ)) (y+(s:ℂ))
  rw [add_sub_add_right_eq_sub] at he
  have hp : 0 < ‖x+(s:ℂ)‖ := norm_pos_iff.mpr (h.nz hs)
  have hq : 0 < ‖y+(s:ℂ)‖ := by linarith
  rw [norm_inv,norm_inv,← one_div,← div_eq_mul_inv]
  exact (div_le_div_iff₀ hq hp).mpr (by linarith)

def reciprocal (a : ℂ → ℂ) (b : ℝ → ℝ) (z : ℂ) (s : ℝ) :=
  (a z + (b s:ℂ))⁻¹

theorem measurable_reciprocal {b : ℝ → ℝ} (hb : Measurable b) (a : ℂ → ℂ) (z : ℂ) :
    Measurable (reciprocal a b z) :=
  (measurable_const.add (Complex.measurable_ofReal.comp hb)).inv

theorem reciprocal_near {a : ℂ → ℂ} {b : ℝ → ℝ} (ha : ContinuousAt a x)
    (hx : a x ≠ 0) (h : Cone d j (a x)) (hj : |j| = 1) (hd : 0 ≤ d)
    (hd' : d ≤ 1) (hb : ∀ᵐ s ∂μ, 0 < b s) :
    ∀ᶠ y in 𝓝 x, ∀ᵐ s ∂μ, ‖reciprocal a b y s‖ ≤ 2*‖reciprocal a b x s‖ := by
  have he : ContinuousAt (fun y => ‖a x-a y‖) x := (continuousAt_const.sub ha).norm
  have hp : ‖a x-a x‖ < ‖a x‖/6 := by
    rw [sub_self,norm_zero]
    exact div_pos (norm_pos_iff.mpr hx) (by norm_num)
  filter_upwards [he.tendsto.eventually (gt_mem_nhds hp)] with y hy
  exact hb.mono fun s hs => reciprocal_bound h hj hd hd' hs hy

theorem reciprocal_continuous {a : ℂ → ℂ} {b : ℝ → ℝ} (ha : ContinuousAt a x)
    (hx : a x ≠ 0) (h : Cone d j (a x)) (hj : |j| = 1) (hd : 0 ≤ d)
    (hd' : d ≤ 1) (hb : ∀ᵐ s ∂μ, 0 < b s) (hm : Measurable b)
    (hi : Integrable (reciprocal a b x) μ) :
    ContinuousAt (fun y => ∫ s, reciprocal a b y s ∂μ) x := by
  apply tendsto_integral_filter_of_dominated_convergence (F := reciprocal a b)
    (f := reciprocal a b x) (fun s => 2*‖reciprocal a b x s‖)
    (Eventually.of_forall fun y => (measurable_reciprocal hm a y).aestronglyMeasurable)
    (reciprocal_near ha hx h hj hd hd' hb) (hi.norm.const_mul _)
  exact hb.mono fun s hs => ((ha.add continuousAt_const).inv₀ (h.nz hs)).tendsto

#print axioms reciprocal_continuous

end NonLocalLib.Application.H7.Fifth
