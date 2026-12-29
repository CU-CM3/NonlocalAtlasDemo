module
public import NonLocalLib.Kernel.FullBase
public import NonLocalLib.Kernel.TraceFootprint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In a transverse column, the one-sided sign is forced outside a short interval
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

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

def flatAt (J : Set E) (x n : E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ y ∈ J, dist y x < ρ → |⟪n,y-x⟫| ≤ δ * dist y x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flatAt.neg (h : flatAt J x n) : flatAt J x (-n) := by
  intro δ hδ
  obtain ⟨ρ,hρ,hf⟩ := h δ hδ
  exact ⟨ρ,hρ,fun y hy hy' => by rw [inner_neg_left,abs_neg]; exact hf y hy hy'⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem transverse_sign (hσ : σ = 1 ∨ σ = -1) (ha : 0 < σ*⟪n,e⟫)
    (hδ : (1+L)*r < δ) (hd : dist (point e y u) x ≤ L*r)
    (hf : |⟪n,point e y u-x⟫| ≤ η * (σ*⟪n,e⟫) * r)
    (he : ‖e‖ = 1) (hx : point e y s ∈ capRegion x n r)
    (hs : s ∉ closedBall u (η*r)) : 0 < σ*(s-u) ∧ σ*(s-u) < δ := by
  have hh := mem_ball.mp hx.1
  have hd' := (dist_triangle_right (point e y s) (point e y u) x).trans_lt (add_lt_add_of_lt_of_le hh hd)
  rw [(isometry_point he y).dist_eq,Real.dist_eq] at hd'
  have ht : 0 < ⟪n,point e y s - x⟫ := hx.2
  have heq : ⟪n,point e y s-x⟫ = ⟪n,point e y u-x⟫ + (σ*(s-u)) * (σ*⟪n,e⟫) := by
    rw [inner_sub_right,inner_sub_right,inner_point,inner_point]
    rcases hσ with rfl|rfl <;> ring
  rw [heq] at ht
  have hlow : -(η*r) < σ*(s-u) := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    linarith [(le_abs_self _).trans hf]
  have hv : |σ*(s-u)| = |s-u| := by
    rw [abs_mul]
    rcases hσ with rfl|rfl <;> simp
  rw [mem_closedBall,Real.dist_eq,not_le,← hv] at hs
  have hpos : 0 < σ*(s-u) := by
    rcases lt_abs.mp hs with h|h <;> nlinarith
  exact ⟨hpos,by linarith [(le_abs_self _).trans_eq hv]⟩

theorem interval_outside (t u : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ENNReal.ofReal ((2-2*η)*r) ≤ volume (Ioo (t-r) (t+r) \ closedBall u (η*r)) := by
  have hs : Ioo (t-r) (t+r) ⊆ (Ioo (t-r) (t+r) \ closedBall u (η*r)) ∪ closedBall u (η*r) :=
    fun x hx => or_iff_not_imp_right.mpr (fun h => ⟨hx,h⟩)
  have hv := (measure_mono (μ:=volume) hs).trans (measure_union_le _ _)
  rw [Real.volume_Ioo,Real.closedBall_eq_Icc,Real.volume_Icc,
    show t+r-(t-r)=2*r by ring,show u+η*r-(u-η*r)=2*η*r by ring] at hv
  rw [Real.closedBall_eq_Icc,show (2-2*η)*r=2*r-2*η*r by ring,
    ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.mpr hv

#print axioms flatAt.neg
#print axioms transverse_sign
#print axioms interval_outside

end NonLocalLib.Kernel.Slicing
