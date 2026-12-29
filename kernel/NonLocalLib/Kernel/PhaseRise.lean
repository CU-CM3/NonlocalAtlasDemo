module
public import NonLocalLib.Kernel.PhaseEndpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segment control by the phase gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {w g v r f : ℝ → ℝ} {x h ε a b : ℝ}
variable {y : ℝ} {F : ℝ → ℝ}

theorem line_cauchy (hg : Integrable g) (hs : Integrable (fun t => g t ^ 2))
    (hy : x < y) :
    (∫ t in Ioc x y, g t)^2 ≤ (y-x) * ∫ t in Ioc x y, g t ^ 2 := by
  let I := Ioc x y
  let m := (∫ t in I, g t)/(y-x)
  have h₁ : IntegrableOn g I := hg.integrableOn
  have h₂ : IntegrableOn (fun t => (g t)^2) I := hs.integrableOn
  have h₃ : IntegrableOn (fun _ : ℝ => m^2) I := integrableOn_const measure_Ioc_lt_top.ne
  have hp : (∫ t in I, 2*m*g t) ≤ ∫ t in I, (g t)^2 + m^2 :=
    integral_mono (h₁.const_mul (2*m)) (h₂.add h₃)
      (fun t => by nlinarith [sq_nonneg (g t-m)])
  rw [integral_const_mul,integral_add h₂ h₃,setIntegral_const,smul_eq_mul] at hp
  have hn := sub_pos.mpr hy
  have hm : volume.real I = y-x := by simp [I,Real.volume_real_Ioc,hy.le]
  rw [hm] at hp
  have he : (∫ t in I, g t) = m*(y-x) := (div_mul_cancel₀ _ hn.ne').symm
  change (∫ t in I, g t)^2 ≤ (y-x) * ∫ t in I, (g t)^2
  rw [he] at hp ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hp hn.le]

theorem phase_rise (hv : SpecialLine univ ∅ v r (fun _ => 0)) (hh : 0 < h)
    (hi : Integrable F) (hf : ∀ t, (r t)^2 ≤ F t) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ y ∂volume.restrict (Ioc x (x+h)),
      (v y)^2 ≤ 2*((v x)^2 + h*meanBulk F h x) := by
  obtain ⟨S,hS,hs⟩ := line_endpoints hv
  have hr : Integrable (fun t => r t ^ 2) := hi.mono_nonneg
    ((hv.volume.aemeasurable.pow_const 2).aestronglyMeasurable) (.of_forall fun _ => sq_nonneg _) (.of_forall hf)
  filter_upwards [hS] with x hx
  filter_upwards [ae_restrict_of_ae hS,ae_restrict_mem measurableSet_Ioc] with y hy hxy
  have hp := line_cauchy hv.volume hr hxy.1
  rw [← hs x hx y hy hxy.1.le] at hp
  have ha : (∫ t in Ioc x y, r t ^ 2) ≤ meanBulk F h x :=
    (integral_mono hr.integrableOn hi.integrableOn hf).trans
      (setIntegral_mono_set hi.integrableOn
        (.of_forall fun t => (sq_nonneg _).trans (hf t))
        (Eventually.of_forall fun _ ht => Ioc_subset_Ioc_right hxy.2 ht))
  have hu := hp.trans (mul_le_mul (by linarith [hxy.2] : y - x ≤ h)
    ha (integral_nonneg fun _ => sq_nonneg _) hh.le)
  nlinarith only [hu,sq_nonneg (v y - 2*v x)]

#print axioms line_cauchy
#print axioms phase_rise

end NonLocalLib.Kernel.PhaseField
