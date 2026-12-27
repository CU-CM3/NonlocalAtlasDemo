module

public import NonLocalLib.Application.E8BoundaryDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform energy through the critical endpoint

The factor δ^(1−2s) stays bounded, even when it no longer tends to zero. At s = 1/2 we still get almost everywhere eventual vanishing.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

theorem cut_uniform [NeZero n] (hs : 0 < s) (hc : s ≤ 1/2) (ht : Thin S K)
    (hb : Bornology.IsBounded S) (hn : S.Nonempty) (hd : 0 < δ) (he : 2*δ ≤ 1) :
    Whole s (cut S δ) ∧ sq (pairs n) (jump s (cut S δ)) ≤ 4*K*budget n s := by
  obtain ⟨hw,hj⟩ := (cut_taper hd hn).global hs (by linarith) hd
    isOpen_thickening.measurableSet hb.thickening.measure_lt_top.ne
  refine ⟨hw,hj.trans ?_⟩
  have hn' := ht.1
  have hb' := budget_nn n s
  have hv := ht.2 (2*δ) (by positivity) he
  have h : δ*δ^(-(2*s)) ≤ 1 := by
    calc
      _ = δ^(1 + -(2*s)) := by rw [Real.rpow_add hd,Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one hd.le (by linarith) (by linarith)
  calc
    _ ≤ 2 * (K*(2*δ) * (δ^(-(2*s)) * budget n s)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (by positivity)) (by norm_num)
    _ = 4*K*budget n s * (δ*δ^(-(2*s))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

open C10.Average

def width (k : ℕ) := radius k / 2

theorem widths (k : ℕ) : 0 < width k ∧ 2*width k ≤ 1 := by
  have hr : radius k ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  exact ⟨by unfold width radius;positivity, by unfold width;linarith⟩

theorem layers_fade (hc : IsCompact S) (hn : S.Nonempty) (ht : Thin S K) (u : X → ℝ) :
    Fades volume (fun k => u * cut S (width k)) := by
  have h : ∀ᵐ x : X ∂volume, x ∉ S := by simpa [ae_iff] using ht.null hc
  filter_upwards [h] with x hx
  have hd := (hc.isClosed.notMem_iff_infDist_pos hn).mp hx
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with k hk
  have hn' : x ∉ thickening (2*width k) S := by
    rw [mem_thickening_iff_infDist_lt hn,not_lt]
    change radius k < infDist x S at hk
    unfold width
    linarith
  rw [Pi.mul_apply,(cut_taper (widths k).1 hn).supp x hn',mul_zero]

end NonLocalLib.Application.E8.Boundary
