module

public import NonLocalLib.Application.F5ScaleInward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The central portion of a thin cylinder is reflected into the lower phase
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def centerBand (x e : X) (r c d ρ : ℝ) :=
  ball x (2*ρ*r) ∩ {y : X | |⟪e,y⟫-c| ≤ d/4}

theorem center_meas (x e : X) (r c d ρ : ℝ) : MeasurableSet (centerBand x e r c d ρ) :=
  measurableSet_ball.inter (isClosed_le
    (show Continuous (fun z => |⟪e,z⟫-c|) by fun_prop) continuous_const).measurableSet

theorem center_finite (x e : X) (r c d ρ : ℝ) : vol (centerBand x e r c d ρ) ≠ ∞ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)

theorem center_neg (x e : X) (r c d ρ : ℝ) :
    centerBand x (-e) r (-c) d ρ = centerBand x e r c d ρ := by
  ext y
  simp only [centerBand,mem_inter_iff,mem_ofPred_eq,inner_neg_left,
    show -⟪e,y⟫ - -c = -(⟪e,y⟫-c) by ring,abs_neg]

theorem reflected (hc : Clean E) (h : Below E x e r c d) (hu : ‖e‖=1)
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < ρ) (hp' : ρ ≤ 1/32)
    (hx : dist q x ≤ 2*ρ*r) (hl : ⟪e,q⟫ < c-d+2*ρ^2*d)
    (hy : q+z ∈ centerBand x e r c d ρ) :
    d/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4*ρ*r ∧ q + -z ∈ E := by
  have hb := mem_ball.mp hy.1
  have hw : |⟪e,q+z⟫-c| ≤ d/4 := hy.2
  rw [inner_add_right,abs_le] at hw
  have hz : ‖z‖ ≤ 4*ρ*r := by
    have ht := dist_triangle (q+z) x q
    rw [show dist (q+z) q = ‖z‖ by simp [dist_eq_norm],dist_comm x q] at ht
    linarith only [ht,hb,hx]
  have h₁ : 2*ρ^2*d ≤ d/16 := by
    have hh : 2*ρ^2 ≤ 1/16 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hd.le]
  have h₂ := real_inner_le_norm e z
  rw [hu,one_mul] at h₂
  refine ⟨by linarith only [hw.1,hl,h₁,h₂,hd],hz,?_⟩
  by_contra hneg
  have ht : dist (q + -z) x < r := by
    have heq : dist (q + -z) q = ‖z‖ := by simp [dist_eq_norm]
    linarith only [dist_triangle (q + -z) q x,heq,hz,hx,mul_le_mul_of_nonneg_right hp' hr.le,hr]
  have hh := h.1 _ (hc.2 hneg) ht
  rw [inner_add_right,inner_neg_right] at hh
  linarith only [hh,hw.1,hl,h₁,hd]

end NonLocalLib.Application.F5.FlatScale
