module

public import NonLocalLib.Application.H9ContinueErrorContour
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Verifying the hypotheses of the sector-integral bound

This connects pointwise kernel estimates with the public library's
unrestricted ray-tail and circular-arc estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}


structure comparison (F G : ℂ → E) (k : ℕ) (t τ R θ q C : ℝ) : Prop where
  nonneg : 0 ≤ C
  finite : onPaths F t⁻¹ R θ
  full : onWhole G t⁻¹ θ
  ray : ∀ r φ : ℝ, t⁻¹ ≤ r → r ≤ R → (φ = θ ∨ φ = -θ) →
    ‖F (point r φ) - G (point r φ)‖ ≤ C*τ^k*r^(q-1)
  tail : ∀ r φ : ℝ, R < r → (φ = θ ∨ φ = -θ) → ‖G (point r φ)‖ ≤ C*r^(q-1-k)
  circle : ∀ φ ∈ Icc (-θ) θ, ‖F (point t⁻¹ φ) - G (point t⁻¹ φ)‖ ≤ C*τ^k*(t⁻¹)^(q-1)

theorem geometry_of_sector (g : Sector τ t⁻¹ R θ) :
    Geometry (-Real.cos θ) θ t τ R := by
  have ht := inv_pos.mp g.radius
  have hc := Real.cos_neg_of_pi_div_two_lt_of_lt g.angle
    (g.limit.trans (lt_add_of_pos_right _ Real.pi_div_two_pos))
  refine ⟨neg_pos.mpr hc,(Real.pi_div_two_pos.trans g.angle).le,ht,g.step,?_⟩
  have hR := g.radius.trans_le g.ray
  rw [mul_comm]
  exact (show 1 ≤ Real.pi by linarith only [Real.pi_gt_three]).trans
    (g.cutoff.symm.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hR.le (Real.sin_le_one _)) g.step.le))

theorem comparison.inner (h : comparison F G k t τ R θ q C)
    (g : Sector τ t⁻¹ R θ) (hr : t⁻¹ ≤ r) (hR : r ≤ R) :
    ‖(differencePart t R θ F G).ray r‖ ≤
      τ^k * (2*C) * (r^(q-1) * Real.exp (-(-Real.cos θ*t)*r)) := by
  rcases hr.eq_or_lt with he|he
  · rw [← he]
    simp only [differencePart,indicator_of_notMem (show t⁻¹ ∉ Ioc t⁻¹ R by simp),
      indicator_of_notMem (show t⁻¹ ∉ Ioi t⁻¹ by simp),sub_zero,norm_zero]
    have hp := g.radius
    have hs := g.step
    have hc := h.nonneg
    positivity
  · simp only [differencePart,indicator_of_mem (show r ∈ Ioc t⁻¹ R from ⟨he,hR⟩),
      indicator_of_mem (show r ∈ Ioi t⁻¹ from he),paired_sub]
    refine (paired_bound (F := fun z => F z-G z) (t := t)
      (fun φ hφ => h.ray _ φ hr hR hφ)).trans_eq ?_
    ring

theorem comparison.outer (h : comparison F G k t τ R θ q C) (g : Sector τ t⁻¹ R θ)
    (hr : t⁻¹ ≤ r) (hR : R < r) :
    ‖(differencePart t R θ F G).ray r‖ ≤
      (2*C) * (r^(q-1-k) * Real.exp (-(-Real.cos θ*t)*r)) := by
  rcases hr.eq_or_lt with he|he
  · rw [← he]
    simp only [differencePart,indicator_of_notMem (show t⁻¹ ∉ Ioc t⁻¹ R by simp),
      indicator_of_notMem (show t⁻¹ ∉ Ioi t⁻¹ by simp),sub_zero,norm_zero]
    exact False.elim (by linarith only [g.ray,hR,he])
  · simp only [differencePart,indicator_of_notMem
      (show r ∉ Ioc t⁻¹ R from fun hh => hR.not_ge hh.2),
      indicator_of_mem (show r ∈ Ioi t⁻¹ from he),zero_sub,norm_neg]
    refine (paired_bound (F := G) (t := t) (fun φ hφ => h.tail _ φ hR hφ)).trans_eq ?_
    ring

theorem comparison.arc (h : comparison F G k t τ R θ q C) (g : Sector τ t⁻¹ R θ)
    (hφ : φ ∈ Icc (-θ) θ) :
    ‖(differencePart t R θ F G).arc φ‖ ≤
      τ^k * (2*C) * (t^(-q) * Real.exp (Real.cos φ)) := by
  have ht := inv_pos.mp g.radius
  have hs := g.step
  have hc := h.nonneg
  simp only [differencePart,circular_norm ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.circle _ hφ) (Real.exp_pos _).le) g.radius.le).trans ?_
  have he : t⁻¹*(t⁻¹)^(q-1) = t^(-q) := by
    rw [Real.rpow_sub g.radius,Real.rpow_one,← mul_div_assoc,
      mul_div_cancel_left₀ _ g.radius.ne',Real.inv_rpow ht.le,Real.rpow_neg ht.le]
  calc
    _ = τ^k * C * (t^(-q) * Real.exp (Real.cos φ)) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hc]) (pow_nonneg hs.le _)) (by positivity)

theorem comparison.controlled (h : comparison F G k t τ R θ q C) (g : Sector τ t⁻¹ R θ) :
    Controlled (differencePart t R θ F G) (-Real.cos θ) θ t τ R q (2*C) k := by
  refine ⟨mul_nonneg (by norm_num) h.nonneg,ray_measurable h.finite h.full,
    circle_measurable h.finite h.full,?_,fun _ => h.inner g,fun _ => h.outer g,fun _ => h.arc g⟩
  intro r _ hr
  simp only [differencePart,indicator_of_notMem (show r ∉ Ioc t⁻¹ R from
    fun hh => hr.not_ge hh.1.le),indicator_of_notMem (show r ∉ Ioi t⁻¹ from
    fun hh => hr.not_ge (le_of_lt hh)),sub_self]

#print axioms comparison.controlled

end NonLocalLib.Application.H9Continue
