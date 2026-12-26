module

public import NonLocalLib.Application.F5ContinueMeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area control from the vertical first variation

Test by the graph height times a planar polynomial cutoff. Its main
term is the area density minus the reciprocal area density. The error
is bounded by the height times a fixed volume. No bound for the
gradient of the graph enters the result.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Graph
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {v : Space n → ℝ} {g : Space n → Space n}
  {x : Space n} {R ε : ℝ}
local notation "X" => Space n

def volUnit (n : ℕ) := (volume : Measure (Space n)).real (ball 0 1)

theorem volUnit_nn (n : ℕ) : 0 ≤ volUnit n := ENNReal.toReal_nonneg

def planeD (x : X) (R : ℝ) (z : X) := (-4 * cap R (‖z-x‖^2)) • (z-x)

theorem plane_test (x : X) (hr : 0 ≤ R) (hx : ‖x‖ + R ≤ 1) :
    Test (fun z => cap R (‖z-x‖^2)^2) (planeD x R) := by
  have hd (z : X) : HasFDerivAt (fun _ => (0:ℝ)) (innerSL ℝ (0:X)) z := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z)
  have h := weight_test (v:=fun _ => 0) (g:=fun _ => 0) x hr hx hd continuous_const
  unfold weight dWeight gap span at h
  unfold planeD
  simpa using h

private theorem area_calc {J U V L c ε : ℝ} (hj : 1 ≤ J) (he : J^2 = 1+U)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hV : |V| ≤ ε) (hL : |L| ≤ J) :
    c^2 * J ≤ c^2 + 4*ε + (V*(-4*c*L)+c^2*U)/J := by
  have hp := zero_lt_one.trans_le hj
  have h : V*c*L ≤ ε * J := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg V) hc').trans hV) hL
      (abs_nonneg _) ((abs_nonneg V).trans hV)
  have h' := mul_le_mul_of_nonneg_left hj (sq_nonneg c)
  rw [show U = J^2 - 1 by linarith]
  field_simp
  linarith

def planarError (n : ℕ) (ε : ℝ) : Space n → ℝ :=
  (ball (0:Space n) 1).indicator (fun _ => 4 * ε)

theorem area_point (v : X → ℝ) (g : X → X) (x : X)
    (hε : 0 ≤ ε) (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε)
    (hr : 0 < R) (hx : ‖x‖ + R ≤ 1) (z : X) :
    weight v x R z * jac (g z) ≤
      cap R (‖z-x‖^2)^2 + planarError n ε z +
      verticalTerm g (dProduct v g (fun y => cap R (‖y-x‖^2)^2) (planeD x R)) z := by
  have hj := jac_pos (g z)
  by_cases hz : ‖z-x‖ < R
  · have hz' := inDisk hx hz
    have hr' : R ≤ 1 := by linarith [norm_nonneg x]
    have hw : weight v x R z ≤ cap R (‖z-x‖^2)^2 :=
      pow_le_pow_left₀ (cap_nn _ _) (cap_decr (le_add_of_nonneg_right (sq_nonneg _))) 2
    refine (mul_le_mul_of_nonneg_right hw hj.le).trans ?_
    have hc : cap R (‖z-x‖^2) ≤ 1 :=
      max_le (by nlinarith [sq_nonneg ‖z-x‖]) zero_le_one
    have hg : |⟪g z,z-x⟫| ≤ jac (g z) :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hz.le.trans hr')).trans (jac_ge_norm _))
    have e := area_calc (jac_ge_one _) (jac_sq _) (cap_nn _ _) hc (hslab z hz') hg
    rw [planarError,indicator_of_mem (mem_ball_zero_iff.mpr hz')]
    simp only [verticalTerm,dProduct,planeD,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact e
  have hz' := le_of_not_gt hz
  have hz₂ := pow_le_pow_left₀ hr.le hz' 2
  have he : 0 ≤ planarError n ε z := indicator_nonneg (fun _ _ => by positivity) z
  simpa [weight,cap_cut v x z hr.le hz',cap_vanish hz₂,dProduct,verticalTerm,planeD] using he

theorem area_upper (hs : Stationary v g) (hε : 0 ≤ ε) (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε)
    (hr : 0 < R) (hx : ‖x‖ + R ≤ 1) :
    average v (fun z => jac (g z)) x R ≤ R^(n+4) * base n + 4*ε * volUnit n := by
  have test := plane_test x hr.le hx
  have hprod := product_test hs.gradient hs.regular test
  have ci : Continuous (fun z => cap R (‖z-x‖^2)^2) :=
    continuous_iff_continuousAt.mpr fun z => (test.1 z).continuousAt
  have ip := ci.integrable_of_hasCompactSupport (μ:=volume)
    (diskSupport (x:=0) (R:=1) fun z hz => (test.2.2 z (by simpa using hz)).1)
  have ie : Integrable (planarError n ε) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have iv := test_vertical_int hs.regular hprod
  have ia := average_int hs.cts (jac_cont.comp hs.regular) x hr.le
  have h := integral_mono ia ((ip.add ie).add iv) (area_point v g x hε hslab hr hx)
  rw [integral_add' (ip.add ie) iv,integral_add' ip ie,hs.vertical _ _ hprod,add_zero,planar x hr,
    planarError,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm _ (4*ε)] at h
  exact h

#print axioms area_upper

end NonLocalLib.Application.F5.Graph
