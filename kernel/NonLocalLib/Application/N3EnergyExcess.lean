module

public import NonLocalLib.Application.N3EnergyClip
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The smooth comparison function

Tao, Tian and Du (2017), pp. 290–292. Prepare both signs
of the error at once. The upper bound of the quadratic
barrier on the body is eight. The shift by its bound ensures
that the excess test vanishes on the full constraint layer.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ a A σ K : ℝ} {k v u du f g : ℝ → ℝ}

def comparison (σ K : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  -σ*u x + K*(barrier x-8)

theorem FluxData.regular (r : FluxData A a u du f g) (hd : δ ≤ 1) :
    BodyRegular δ u := by
  obtain ⟨M,hM,h⟩ := derivative_control r.shift
  refine ⟨fun x hx => (r.first x (body_subset hd hx)).continuousAt.continuousWithinAt,
    M+|a|,by positivity,fun x hx y hy => ?_⟩
  have b := h x (body_subset hd hx) y (body_subset hd hy)
  rw [abs_sub_comm (removeSlope _ _ x)] at b
  have e : u y-u x = (removeSlope a u y-removeSlope a u x) + a*(y-x) := by
    unfold removeSlope
    ring
  rw [e,add_mul]
  refine (abs_add_le _ _).trans (add_le_add b ?_)
  rw [abs_mul]

theorem comparison_regular (r : FluxData A a u du f g) (hd : δ ≤ 1)
    (σ K : ℝ) : BodyRegular δ (comparison σ K u) := by
  have h := r.regular hd
  obtain ⟨M,hM,b⟩ := h.lip
  refine ⟨?_,|σ| * M + |K| * 6,by positivity,fun x hx y hy => ?_⟩
  · have hu := h.cont
    unfold comparison barrier
    exact (continuousOn_const.mul hu).add (by fun_prop)
  have x' := body_subset hd hx
  have y' := body_subset hd hy
  have bb : |barrier y - barrier x| ≤ 6 * |y-x| := by
    have e : barrier y - barrier x = (x+y+2)*(y-x) := by unfold barrier;ring
    rw [e,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨by linarith [x'.1,y'.1],by linarith [x'.2,y'.2]⟩) (abs_nonneg _)
  have e : comparison σ K u y - comparison σ K u x =
      -σ*(u y-u x) + K*(barrier y - barrier x) := by unfold comparison;ring
  rw [e,add_mul,mul_assoc,mul_assoc |K|]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (b x hx y hy) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bb (abs_nonneg _)

theorem comparison_out (hd : δ ≤ 1) (hK : 0 ≤ K)
    (hv : ∀ x ∉ L, v x = 0) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (σ : ℝ) (x : ℝ) (hx : x ∉ L) :
    σ*v x + restrictBody δ (comparison σ K u) x ≤ 0 := by
  rw [hv x hx,mul_zero,zero_add]
  by_cases h : x ∈ body δ
  · have xe := body_subset hd h
    have hx' : 1 ≤ x := le_of_not_gt fun lt => hx ⟨h.1,lt⟩
    have b : barrier x ≤ 8 := by unfold barrier;nlinarith [xe.2]
    rw [restrict_val _ h,comparison,hu x ⟨hx',xe.2⟩,mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr b)
  rw [restrictBody,indicator_of_notMem h]

theorem comparison_test (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (r : FluxData A a u du f g) (hK : 0 ≤ K) (σ : ℝ)
    (hv : ZeroTest δ k v) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ZeroTest δ k (clipped σ v (restrictBody δ (comparison σ K u))) := by
  have h := comparison_regular r hd.2 σ K
  exact clipped_test p hd.1 hv.toEnergyField ⟨h.square,h.finite p hd.1⟩
    (comparison_out hd.2 hK hv.zero hu σ)

#print axioms comparison_test

end NonLocalLib.Application.N3.Mixed
