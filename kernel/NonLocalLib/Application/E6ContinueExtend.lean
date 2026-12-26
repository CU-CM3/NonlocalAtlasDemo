module

public import NonLocalLib.Application.E6ContinueSpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · An energy test identity for bounded functions of two L¹ states

If F is continuous at (0,0) and vanishes there, the superlevel sets of
F(u,v) have finite measure. Trimming small values gives L² functions
without increasing their gradient norms. This covers both approximate
sign tests and bounded pressure traces.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Density

open E6TimePairing E6Conservation E12Energy Module Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c K B : ℝ} {f w : E → ℝ}
    {G H : Energy (jumps μ σ c)}

open E6Dissipation

theorem trim_lip (n : ℕ) (x y : ℝ) : |trim 1 n x - trim 1 n y| ≤ |x-y| := by
  have h₀ := le_abs_self (x-y)
  have h₁ := neg_le_abs (x-y)
  have hn := ε_pos n
  simp only [trim,rpow_one,max_def,abs_le]
  split_ifs <;> constructor <;> linarith

theorem shrink {X : Type*} [MeasurableSpace X] {κ : Measure (X × X)}
    {g : X → ℝ} {P : Energy κ} (hg : Lift κ g P) (n : ℕ) :
    ∃ Q, Lift κ (trim 1 n ∘ g) Q ∧ ‖Q‖^2 ≤ ‖P‖^2 := by
  have hm : Measurable (trim 1 n ∘ g) := by
    have h := hg.meas
    unfold trim
    fun_prop
  have h₀ : ∀ᵐ z ∂κ, ‖inc (trim 1 n ∘ g) z‖ ≤ ‖P z‖ := by
    filter_upwards [hg.rep] with z hz
    rw [hz,Real.norm_eq_abs,Real.norm_eq_abs]
    exact trim_lip _ _ _
  have hp : MemLp (inc (trim 1 n ∘ g)) 2 κ :=
    (Lp.memLp P).of_le ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).aestronglyMeasurable h₀
  refine ⟨hp.toLp _,⟨hm,hp.coeFn_toLp⟩,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hp.coeFn_toLp,h₀] with z hz h
  rwa [hz]

theorem extended (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (h : SmoothIdentity μ (jumps μ σ c) f H) (hf : Integrable f μ)
    (hw : Lift (jumps μ σ c) w G) (hb : ∀ x, |w x| ≤ B)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousAt F (0,0)) (hz : F (0,0) = 0)
    {u v : E → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (he : ∀ᵐ x ∂μ, w x = F (u x,v x)) :
    E5Tests.dual μ f w = ⟪H,G⟫ := by
  let g := fun n => trim 1 n ∘ w
  have hK (n : ℕ) (x : E) : |g n x| ≤ B := by
    have h₀ := trim_size zero_lt_one n (w x)
    rw [rpow_one] at h₀
    exact h₀.trans (hb x)
  choose P hp hd using fun n => shrink hw n
  have hi (n : ℕ) : Integrable (fun x => (g n x)^2) μ := by
    obtain ⟨δ,hδ,h₀⟩ := Metric.continuousAt_iff.mp hF _ (ε_pos n)
    apply ((hu.abs.add hv.abs).mul_const (B^2/δ)).mono'
      ((hp n).meas.pow_const _).aestronglyMeasurable
    filter_upwards [he] with x hx
    simp only [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply]
    change (g n x)^2 ≤ _
    by_cases ht : |u x|+|v x| < δ
    · have h₁ : dist (u x,v x) ((0,0):ℝ × ℝ) < δ := by
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
        exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans_lt ht,
          (le_add_of_nonneg_left (abs_nonneg _)).trans_lt ht⟩
      have hl := h₀ h₁
      rw [hz,Real.dist_eq,sub_zero,← hx] at hl
      rw [show g n x = 0 from trim_zero n 1 hl.le,zero_pow (by decide : 2 ≠ 0)]
      positivity
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (hK n x) 2).trans
    rw [← mul_div_assoc,le_div_iff₀ hδ,mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt ht) (sq_nonneg _)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (w x)) := by
    exact Eventually.of_forall fun x => by
      simpa only [g,Function.comp_apply,E6Mild.identity] using trim_lim zero_lt_one (w x)
  exact pass (withDensity_absolutelyContinuous _ _) hf hw hp hK hd ht
    (fun n => spatial hσ hc h hf (hp n) (hK n) (hi n))

#print axioms extended

end Density

end NonLocalLib.Application.E6Continue
