module
public import NonLocalLib.Kernel.SectionDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A transverse half-ball contains a segment of controlled length on each nearby graph fibre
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
variable {L K σ δ : ℝ} {P : Set E}

/-- A chart with a Lipschitz inverse to projection along e. -/
def graphControl (J : Set E) (e : E) (L : ℝ) : Prop :=
  ∀ z z' : Screen e, ∀ t t' : ℝ, point e z t ∈ J → point e z' t' ∈ J →
    dist (point e z' t') (point e z t) ≤ L * dist z' z

def capRegion (x n : E) (r : ℝ) := ball x r ∩ {y | 0 < ⟪n,y-x⟫}

def signStrip (t σ K r : ℝ) := {s : ℝ | K*r < σ*(s-t) ∧ σ*(s-t) < (K+1)*r}

theorem strip_size (t : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    volume (signStrip t σ K r) = ENNReal.ofReal r := by
  rcases hσ with rfl|rfl
  · have he : signStrip t 1 K r = Ioo (t+K*r) (t+(K+1)*r) := by
      ext s
      simp only [signStrip,mem_ofPred_eq,mem_Ioo,one_mul]
      constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
    rw [he,Real.volume_Ioo,show t+(K+1)*r-(t+K*r) = r by ring]
  have he : signStrip t (-1) K r = Ioo (t-(K+1)*r) (t-K*r) := by
    ext s
    simp only [signStrip,mem_ofPred_eq,mem_Ioo,neg_one_mul]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
  rw [he,Real.volume_Ioo,show t-K*r-(t-(K+1)*r) = r by ring]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cap_segment (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hr : 0 < r)
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 < σ * ⟪n,e⟫)
    (hk : 0 < K) (hl : L < K * (σ * ⟪n,e⟫))
    {x y : E} (hd : dist y x ≤ L*r) {u : ℝ} (hu : K*r < σ*u)
    (hv : σ*u < (K+1)*r) :
    y + u • e ∈ capRegion x n ((L+K+1)*r) := by
  have ha : 0 < σ*u := (mul_pos hk hr).trans hu
  have hb : ‖u‖ = σ*u := by
    rw [Real.norm_eq_abs,← abs_of_pos ha,abs_mul]
    rcases hσ with rfl|rfl <;> simp
  constructor
  · rw [mem_ball]
    apply (dist_triangle _ y _).trans_lt
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,hb]
    linarith
  change 0 < ⟪n,y+u • e-x⟫
  rw [show y+u • e-x = y-x + u • e by abel,inner_add_right,real_inner_smul_right]
  have hq := (abs_real_inner_le_norm n (y-x))
  rw [hn,one_mul,← dist_eq_norm] at hq
  have hw := mul_lt_mul_of_pos_right hu ht
  have hh : σ*u * (σ * ⟪n,e⟫) = u * ⟪n,e⟫ := by
    rcases hσ with rfl|rfl <;> ring
  rw [hh] at hw
  linarith [(abs_le.mp hq).1,mul_lt_mul_of_pos_right hl hr]

#print axioms strip_size
#print axioms cap_segment

end NonLocalLib.Kernel.Slicing
