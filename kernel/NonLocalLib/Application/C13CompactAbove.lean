module

public import NonLocalLib.Application.C13CompactSplit
public import NonLocalLib.Application.C13CompactStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence below the higher exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ B R : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω S : Set (Space n)} {F : ℕ → Space n → ℝ}

theorem above (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hm : ∀ i, InP p (F i)) (ht : Tendsto (fun i => size p (F i)) atTop (𝓝 0))
    (hb : ∀ i, InP r (F i) ∧ size r (F i) ≤ B) :
    Vanishes (ENNReal.ofReal q) F := by
  have hq := hp.trans hpq
  have hr := hq.trans hqr
  have i (j) := (split hp hpq hqr one_pos (hm j) (hb j).1).1
  have hu : Tendsto (fun i => moment p (F i)) atTop (𝓝 0) := by
    have l := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp ht
    simp only [Function.comp_def,Real.zero_rpow hp.ne'] at l
    exact l.congr' (Eventually.of_forall fun j => (moment_size hp (hm j)).symm)
  have hv : Tendsto (fun i => moment q (F i)) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun b l => Eventually.of_forall fun _ => l.trans_le (moment_nn _ _),?_⟩
    intro ε he
    have u := (tendsto_rpow_neg_atTop (sub_pos.mpr hqr)).mul_const (B^r)
    rw [zero_mul] at u
    obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (u.eventually (gt_mem_nhds (half_pos he)))).exists
    have a := hu.const_mul (R^(q-p))
    rw [mul_zero] at a
    filter_upwards [a.eventually (gt_mem_nhds (half_pos he))] with j hj
    apply lt_of_le_of_lt (split hp hpq hqr hR (hm j) (hb j).1).2
    have f := Real.rpow_le_rpow (size_nn _ _) (hb j).2 hr.le
    rw [moment_size hr (hb j).1]
    exact (add_lt_add hj ((mul_le_mul_of_nonneg_left f
      (Real.rpow_nonneg hR.le _)).trans_lt h)).trans_eq (add_halves ε)
  have l := (Real.continuous_rpow_const (inv_nonneg.mpr hq.le)).continuousAt.tendsto.comp hv
  simp only [Function.comp_def,Real.zero_rpow (inv_ne_zero hq.ne')] at l
  exact of_size i (l.congr' (Eventually.of_forall fun j => (size_moment hq (i j)).symm))

end NonLocalLib.Application.C13.Compact
