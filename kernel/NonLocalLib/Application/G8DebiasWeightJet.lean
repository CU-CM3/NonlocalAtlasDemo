module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasTaylor
public import NonLocalLib.Application.G8DebiasBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Bounds from local derivatives of the singular weight
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {A L R T J U F D₁ : ℝ}

structure Weight (γ : Vec d → ℝ) (x : Vec d) (h A L R : ℝ) : Prop where
  bounds : 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ R
  smooth : ContDiffOn ℝ 2 γ (ball x (2*h))
  val : |γ x| ≤ A
  first : 2*‖D γ x‖ ≤ L
  second : ∀ y ∈ ball x (2*h), 2*‖H γ y‖ ≤ R

theorem second_norm {w : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
    (hw : 2*‖w‖ ≤ J) {z : Vec d} (hz : ‖z‖ < 2) : |w z z| ≤ 2*J := by
  have hb : ‖w z‖ ≤ J := ((w.le_opNorm z).trans (by nlinarith [norm_nonneg w]))
  rw [← Real.norm_eq_abs]
  exact ((w z).le_opNorm z).trans (by nlinarith [norm_nonneg (w z)])

theorem second_order (hh : 0 < h) (hv : ContDiffOn ℝ 2 v (ball x (2*h)))
    (h2 : ∀ y ∈ ball x (2*h), 2*‖H v y‖ ≤ J)
    {y : Vec d} (hy : dist y x < 2*h) :
    |v y-v x-h*linear (gradAt v x) (delta h x y)| ≤ J*h^2 := by
  obtain ⟨hz,he⟩ := displace hh hy
  obtain ⟨t,ht,ha⟩ := taylor hh hv hz
  have hb := second_norm (h2 _ (segment hh hz (Ioo_subset_Icc_self ht))) hz
  rw [he] at ha
  rw [lin_grad,ha,add_sub_cancel_left,abs_div,abs_mul,abs_of_pos (by positivity : 0 < h^2),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg h)]

theorem weight (hh : 0 < h) (hv : Weight γ x h A L R) :
    Multiplier x h γ (gradAt γ x) A L (h*R) := by
  have h0 := hv.first
  refine ⟨⟨hv.bounds.1,hv.bounds.2.1,mul_nonneg hh.le hv.bounds.2.2⟩,hv.val,
    basis_bound (by linarith [norm_nonneg (D γ x)]),?_,?_⟩
  · intro y hy
    rw [lin_grad,← Real.norm_eq_abs]
    exact ((D γ x).le_opNorm _).trans (by
      nlinarith [(displace hh hy).1,norm_nonneg (D γ x)])
  intro y hy
  exact (second_order hh hv.smooth hv.second hy).trans (le_of_eq (by ring))

end NonLocalLib.Application.G8.Debias
