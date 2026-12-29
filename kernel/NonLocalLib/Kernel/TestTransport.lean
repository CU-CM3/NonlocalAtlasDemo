module
public import NonLocalLib.Kernel.TestSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quantitative comparison between a tested force and its local averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {μ : Measure (Body d)} [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
  {F G E : Pair d → ℝ} {A W : ℕ → Pair d → ℝ}

theorem transport_error (hU : MeasurableSet U) (hm : 0 < m) (hd : 0 < ε)
    (hη : 0 < η) (hf : Quadratic (μ.prod volume) F C)
    (hi : Integrable (fun y => F y * G y) (μ.prod (volume.restrict U)))
    (he : Integrable (fun y => E y * chainAverage m ε F y) (μ.prod (volume.restrict U)))
    (hc : ∀ᵐ ξ ∂μ, ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ (m:ℝ)*ε →
      |G (step t (ξ,x)) - E (ξ,x)| ≤ η ∧ (x ∉ U → G (step t (ξ,x)) = 0)) :
    |(∫ y, F y * G y ∂μ.prod (volume.restrict U)) -
     (∫ y, E y * chainAverage m ε F y ∂μ.prod (volume.restrict U))| ≤
      η * ((μ.prod (volume.restrict U)).real univ + C) := by
  let ν := μ.prod (volume.restrict U)
  have hle : ν ≤ μ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  obtain ⟨ha,ha'⟩ := transport_test hU hm hd hi hc
  obtain ⟨hb,hb'⟩ := chain_integral hf.mem.integrable_sq hm ε
  let R := chainAverage m ε (fun y => (F y)^2)
  have hr : (∫ y, R y ∂ν) ≤ C := by
    refine (integral_mono_measure hle ?_ hb).trans (hb'.trans_le hf.bound)
    exact .of_forall fun y => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hi' := (integrable_const (μ := ν) (1:ℝ)).add (hb.mono_measure hle)
  rw [← ha',← integral_sub ha he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi'.const_mul η) ?_).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with y hy
    rw [Real.norm_eq_abs]
    apply blend_error hm
    intro i hi
    have hl : (i:ℝ) ≤ m := by exact_mod_cast hi.le
    have hx := (hy y.2 (i*ε) (by positivity) (mul_le_mul_of_nonneg_right hl hd.le)).1
    let u := step (i*ε) y
    change |F u * G u - E y * F u| ≤ η * (1 + (F u)^2)
    rw [mul_comm (E y),← mul_sub,abs_mul,mul_comm η]
    exact mul_le_mul (by nlinarith [sq_abs (F u),sq_nonneg (|F u|-1)]) hx
      (abs_nonneg _) (by positivity)
  · change (∫ y, η * (1 + R y) ∂ν) ≤ η * (ν.real univ + C)
    rw [integral_const_mul,integral_add (integrable_const _) (hb.mono_measure hle)]
    simpa using mul_le_mul_of_nonneg_left (add_le_add_right hr (ν.real univ)) hη.le

#print axioms transport_error

end NonLocalLib.Kernel.BondPassage
