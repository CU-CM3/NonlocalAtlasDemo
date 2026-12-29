module
public import NonLocalLib.Kernel.ScaleSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gap between vertical readings forces separation of their base points
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

theorem scaleFit.gap (hx : scaleFit f x s R K) (hy : scaleFit f y s R K)
    (hi : Integrable f volume) (h1 : screenPoint f x) (h2 : screenPoint f y)
    (hK : 0 ≤ K) (hR : 0 < R) {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hs : 3 * (δ*R) ≤ s) (hu : δ ≤ 1) (hb : 8*K*δ ≤ a/2)
    (hg : a * R ≤ f y - f x) :
    R ≤ (δ⁻¹ + (K + 3*K/δ)/(a/2)) * dist y x := by
  have ht := dist_nonneg (x:=y) (y:=x)
  rw [add_mul]
  by_cases he : dist y x ≤ δ * R
  · apply le_add_of_nonneg_of_le (by positivity)
    have hr : 0 < δ*R := mul_pos hd hR
    have hv := mul_le_of_le_one_left hR.le hu
    have hA := hx.to_average hi h1 hK hr hs hv
    have hB := hy.to_average hi h2 hK hr hs hv
    have hC := hx.increment hK hr hs hv he
    have eq : 3*K*R*(dist y x / (δ*R)) = 3*K/δ * dist y x := by field_simp
    rw [eq,abs_le] at hC
    rw [abs_le] at hA hB
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hb hR.le]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (le_inv_mul_iff₀ hd).mpr (not_le.mp he).le

theorem gap_parameter {a b : ℝ} (ha : 0 < a) (hs : 0 < s) (hK : 0 ≤ K) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 8*K*δ ≤ a/2 ∧ 3*(δ*b) ≤ s := by
  let δ := min (min 1 (a/(16*(K+1)))) (s/(3*b))
  have hd : 0 < δ := by unfold δ; positivity
  have h := le_min_iff.mp (show δ ≤ _ from (min_le_left _ _))
  refine ⟨δ,hd,h.1,?_,?_⟩
  · have ht := (le_div_iff₀ (by positivity)).mp h.2
    linarith
  · have ht := (le_div_iff₀ (by positivity : 0 < 3*b)).mp (show δ ≤ s/(3*b) from min_le_right _ _)
    linarith

#print axioms scaleFit.gap
#print axioms gap_parameter

end NonLocalLib.Kernel.Slicing
