module

public import NonLocalLib.Application.C7Korn
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Spatial differences on the displacement Hilbert space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


abbrev Fields (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] :=
  Lp V 2 (volume : Measure E)

def tr (z : E) : Fields E V →ₗᵢ[ℝ] Fields E V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x+z) (measurePreserving_add_right volume z)

def diff (z : E) : Fields E V →L[ℝ] Fields E V :=
  (tr z).toContinuousLinearMap - ContinuousLinearMap.id ℝ _

theorem diff_apply (z : E) (u : Fields E V) : diff z u = tr z u - u := rfl

theorem tr_ae (z : E) (u : Fields E V) :
    ∀ᵐ x : E, tr z u x = u (x+z) :=
  Lp.coeFn_compMeasurePreserving u _

theorem tr_cont (u : Fields E V) : Continuous (fun z => tr z u) := by
  let q : C(E × E,E) := ⟨fun t => t.2+t.1, continuous_snd.add continuous_fst⟩
  have hh : Continuous q.curry := q.curry.continuous
  exact (continuous_const (y := u)).compMeasurePreservingLp hh
    (fun z => measurePreserving_add_right volume z) ENNReal.ofNat_ne_top

theorem diff_cont (u : Fields E V) : Continuous (fun z => diff z u) :=
  (tr_cont u).sub continuous_const

theorem diff_bound (z : E) (u : Fields E V) : ‖diff z u‖ ≤ 2 * ‖u‖ := by
  rw [diff_apply, two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map])

theorem diff_ae (z : E) (u : Fields E V) :
    ∀ᵐ x : E, diff z u x = u (x+z)-u x := by
  filter_upwards [tr_ae z u, Lp.coeFn_sub (tr z u) u] with x hx h
  rw [diff_apply,h, Pi.sub_apply,hx]

theorem tr_tr (h z : E) (u : Fields E V) :
    tr h (tr z u) = tr (h+z) u := by
  apply Lp.ext
  filter_upwards [tr_ae h (tr z u),tr_ae (h+z) u,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (tr_ae z u)]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,add_assoc]

theorem tr_zero (u : Fields E V) : tr (0:E) u = u := by
  apply Lp.ext
  filter_upwards [tr_ae 0 u] with x hx
  simpa using hx

theorem diff_comm (h z : E) (u : Fields E V) :
    diff h (diff z u) = diff z (diff h u) := by
  simp only [diff_apply,map_sub,tr_tr]
  rw [add_comm z h]
  abel

theorem dual_diff (z : E) (u v : Fields E V) :
    ⟪diff z u,v⟫ = ⟪u,diff (-z) v⟫ := by
  have h := (tr z).inner_map_map u (tr (-z) v)
  rw [tr_tr,add_neg_cancel,tr_zero] at h
  rw [diff_apply,diff_apply,inner_sub_left,inner_sub_right,h]

end NonLocalLib.Application.C7.Interior
