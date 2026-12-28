module

public import NonLocalLib.Application.E8FifthCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · An order estimate from the Dirichlet form

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
A source in H* paired with a bounded test equals the integral in
the energy representation. The form is used through the standard
normal contraction property. No order relation of the solutions,
contraction of the evolution or pointwise Kato inequality is input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

structure Energy (μ : Measure X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  value : H → X → ℝ
  meas : ∀ z, Measurable (value z)
  sub : ∀ z w, value (z-w) =ᵐ[μ] value z - value w
  smul : ∀ (d : ℝ) z, value (d • z) =ᵐ[μ] (fun x => d * value z x)
  normal : ∀ T : ℝ → ℝ, LipschitzWith 1 T → T 0 = 0 →
    ∀ z, ∃ w, value w =ᵐ[μ] T ∘ value z ∧ ‖w‖ ≤ ‖z‖

variable {E : Energy μ H} {z₁ z₂ : H}

structure Source (E : Energy μ H) (z : H) (f : X → ℝ) : Prop where
  int : Integrable f μ
  test : ∀ w : H, (∃ B : ℝ, ∀ᵐ x ∂μ, ‖E.value w x‖ ≤ B) →
    (∫ x, f x * E.value w x ∂μ) = ⟪z,w⟫

theorem Source.difference (h : Source E z₁ f) (g' : Source E z₂ g) (d : ℝ) :
    Source E (z₁-d • z₂) (fun x => f x-d*g x) := by
  refine ⟨h.int.sub (g'.int.const_mul d),?_⟩
  intro w hw
  obtain ⟨B,hB⟩ := hw
  have hf := h.int.mul_bdd (E.meas w).aestronglyMeasurable hB
  have hg := g'.int.mul_bdd (E.meas w).aestronglyMeasurable hB
  simp_rw [sub_mul,mul_assoc d]
  rw [integral_sub hf (hg.const_mul _),integral_const_mul,h.test w ⟨B,hB⟩,
    g'.test w ⟨B,hB⟩,inner_sub_left,real_inner_smul_left]

theorem Source.cut (h : Source E z₁ f) (hε : 0 < ε) :
    (∫ x, f x * increment ε (E.value z₁ x) ∂μ) ≤ 0 := by
  obtain ⟨w,hw,hn⟩ := E.normal _ (soften_lipschitz hε) (soften_zero hε) z₁
  have hv : E.value (w-z₁) =ᵐ[μ] fun x => ε*increment ε (E.value z₁ x) := by
    filter_upwards [E.sub w z₁,hw] with x hx hx'
    rw [hx,Pi.sub_apply,hx',Function.comp_apply,increment,mul_div_cancel₀ _ hε.ne']
  have hb : ∀ᵐ x ∂μ, ‖E.value (w-z₁) x‖ ≤ ε := by
    filter_upwards [hv] with x hx
    rw [hx,Real.norm_of_nonneg (mul_nonneg hε.le (increment_unit hε _).1)]
    exact mul_le_of_le_one_right hε.le (increment_unit hε _).2
  have hle : ⟪z₁,w-z₁⟫ ≤ 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left hn (norm_nonneg z₁),
      (le_abs_self _).trans (abs_real_inner_le_norm z₁ w)]
  have hid := h.test _ ⟨_,hb⟩
  apply le_of_mul_le_mul_left _ hε
  rw [mul_zero,← integral_const_mul]
  refine le_trans (le_of_eq ?_) (hid.le.trans hle)
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]
  ring

theorem Source.sign (h : Source E z₁ f) :
    (∫ x, (if E.value z₁ x < 0 then f x else (0:ℝ)) ∂μ) ≤ 0 := by
  let Y := fun ε x => f x * increment ε (E.value z₁ x)
  have he : Tendsto (fun ε => ∫ x, Y ε x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (if E.value z₁ x < 0 then f x else (0:ℝ)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_
      h.int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hi : Measurable (fun x => increment ε (E.value z₁ x)) :=
        (((soften_lipschitz (show 0 < ε from hε)).continuous.measurable.comp
          (E.meas z₁)).sub (E.meas z₁)).div_const ε
      exact h.int.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply Eventually.of_forall
      intro x
      have hu := increment_unit (show 0 < ε from hε) (E.value z₁ x)
      unfold Y
      rw [norm_mul,Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hu.2
    apply Eventually.of_forall
    intro x
    have hh := (increment_limit (E.value z₁ x)).const_mul (f x)
    simpa only [mul_ite,mul_one,mul_zero] using hh
  exact le_of_tendsto he (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h.cut hε)

#print axioms Source.difference
#print axioms Source.sign

end NonLocalLib.Application.E8Fifth
