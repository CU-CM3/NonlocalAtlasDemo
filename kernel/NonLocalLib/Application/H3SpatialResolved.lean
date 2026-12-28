module

public import NonLocalLib.Application.H3JumpBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · J1 convergence for the spatial walk from its finite-dimensional limit

Use the deterministic counting schedule and make the number of cells
independent of the normalization index. This yields local J1 convergence
along any sequence of real scales diverging to infinity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

def counting (r t : ℝ) := ⌊r * max t 0⌋₊

theorem counting_schedule (hr : 0 < r) : Schedule (counting r) := by
  intro i
  refine ⟨(i:ℝ)/r,fun t ht => ?_⟩
  rw [counting,max_eq_left ht,Nat.le_floor_iff (mul_nonneg hr.le ht),div_le_iff₀ hr,mul_comm r]

theorem counting_tick (hr : 0 < r) (hh : 0 < h) (i : ℕ) :
    (counting r (tick h i):ℝ)/r ≤ tick h i ∧
    tick h i < (counting r (tick h i):ℝ)/r + 1/r := by
  rw [counting,max_eq_left (tick_nn hh i),← add_div,div_le_iff₀ hr,lt_div_iff₀ hr,mul_comm r]
  exact ⟨Nat.floor_le (by unfold tick; positivity),Nat.lt_floor_add_one _⟩

theorem grid {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    ∃ h ∈ Ioo (0:ℝ) d, ∃ n, tick h n = L := by
  obtain ⟨n,hn⟩ := exists_nat_gt (L/d)
  have hn' : 0 < (n:ℝ) := (div_pos hL hd).trans hn
  refine ⟨L/n,⟨div_pos hL hn',(div_lt_iff₀ hn').mpr ?_⟩,n,?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  rw [tick,mul_div_cancel₀ _ hn'.ne']

theorem spatial_resolved (p : Sample P Y) (hs : SpatialMarginals Unit P Q B Y A)
    (hc : ∀ w, IsCadlag (A w)) (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) :
    Resolved P (fun n => scaled B Y (u n)) atTop := by
  intro L hL ε he η hη
  have hv := div_pos hη hL
  obtain ⟨δ,hδ,hd⟩ := p.control hs hc ha hu (half_pos he) hv
  obtain ⟨h,⟨hh,h'⟩,m,hm⟩ := grid hL (lt_min he (half_pos hδ))
  refine ⟨h,⟨hh,(lt_min_iff.mp h').1⟩,m,hm.ge,?_⟩
  filter_upwards [hd,hu.eventually (eventually_gt_atTop (2/δ))] with n hn hr
  have hr' := lt_trans (show (0:ℝ) < 2/δ by positivity) hr
  have hn' : 1/u n ≤ δ/2 := by
    rw [div_le_div_iff₀ hr' zero_lt_two,one_mul,mul_comm δ]
    exact ((div_lt_iff₀ hδ).mp hr).le
  have hp := counting_schedule hr'
  have hi (i) (_ : i < m) : (cost (counting (u n)) h i:ℝ)/u n ≤ δ := by
    rw [cost_eq hp hh]
    have hl := (counting_tick hr' hh (i+1)).1
    have hl' := hl.trans_eq (tick_succ h i)
    linarith [(counting_tick hr' hh i).2,(lt_min_iff.mp h').2]
  have hf := failures (Y := Y) (F := B (u n)) (n := m) hp (half_pos he) hh
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at hf
  refine (measureReal_mono (μ := P) hf).trans ((hn.budget hp hr' hh hv.le hi).trans ?_)
  exact (mul_le_mul_of_nonneg_left ((counting_tick hr' hh m).1.trans_eq hm) hv.le).trans_eq
    (div_mul_cancel₀ _ hL.ne')

#print axioms spatial_resolved

end NonLocalLib.Application.H3.Jump
