module

public import NonLocalLib.Application.F5ContinueFirstVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted mean value inequality for affine heights

An affine function of the height is harmonic along the stationary
graph. Integrating the first variations gives monotonicity of its
normalized polynomial averages where the function is nonnegative.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Graph
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {v u : Space n → ℝ} {g : Space n → Space n}
  {x : Space n} {R a b : ℝ}
local notation "X" => Space n

def average (v u : X → ℝ) (x : X) (R : ℝ) :=
  ∫ z, weight v x R z * u z

theorem weight_cts (hv : Continuous v) (x : X) (R : ℝ) : Continuous (weight v x R) := by
  unfold weight cap gap; fun_prop

theorem average_int (hv : Continuous v) (hu : Continuous u) (x : X) (hr : 0 ≤ R) :
    Integrable (fun z => weight v x R z * u z) := by
  apply ((weight_cts hv x R).mul hu).integrable_of_hasCompactSupport
  refine diskSupport (x:=x) (R:=R) ?_
  intro z hz
  simp [weight,cap_cut v x z hr hz]

theorem gap_nn (v : X → ℝ) (x z : X) : 0 ≤ gap v x z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cap_le (v : X → ℝ) (x z : X) (R : ℝ) :
    cap R (gap v x z) ≤ R^2 :=
  max_le (sub_le_self _ (gap_nn v x z)) (sq_nonneg _)

theorem rate_cts (hv : Continuous v) (hu : Continuous u) (x : X) (R : ℝ) :
    Continuous (radialRate v u x R) := by
  unfold radialRate cap gap; fun_prop

theorem rate_deriv (v u : X → ℝ) (x z : X) (R : ℝ) :
    HasDerivAt (fun t => weight v x t z * u z) (radialRate v u x R z) R := by
  have h := ((sq_pos_part _).comp R ((hasDerivAt_pow 2 R).sub_const (gap v x z))).mul_const (u z)
  convert h using 1
  · rfl
  simp only [radialRate,cap,Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one]
  ring

theorem radial_control (v : X → ℝ) (hu : Continuous u) (x : X) :
    ∃ B : X → ℝ, Integrable B ∧ ∀ᵐ z ∂volume, ∀ r ∈ Ioo (0:ℝ) 2,
      ‖radialRate v u x r z‖ ≤ B z := by
  let S := closedBall x 2
  let B := fun z => 32 * ‖u z‖
  have hb : Continuous B := continuous_const.mul hu.norm
  refine ⟨S.indicator B,(integrable_indicator_iff measurableSet_closedBall).mpr
    (hb.continuousOn.integrableOn_compact (isCompact_closedBall _ _)),?_⟩
  filter_upwards with z
  intro r hr
  by_cases hm : z ∈ S
  · rw [indicator_of_mem hm,radialRate,norm_mul]
    have h := cap_nn r (gap v x z)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hr.1]) h)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hs : cap r (gap v x z) ≤ 4 :=
      (cap_le v x z r).trans (by nlinarith [hr.1,hr.2])
    nlinarith [mul_le_mul_of_nonneg_right hr.2.le h]
  have h₂ : 2 ≤ ‖z-x‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_ge hm
  rw [indicator_of_notMem hm]
  simp [radialRate,cap_cut v x z hr.1.le (hr.2.le.trans h₂)]

theorem average_deriv (hv : Continuous v) (hu : Continuous u) (x : X)
    (hr : R ∈ Ioo (0:ℝ) 2) :
    Integrable (radialRate v u x R) ∧
      HasDerivAt (average v u x) (∫ z, radialRate v u x R z) R := by
  obtain ⟨B,hB,hb⟩ := radial_control v hu x
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r z => weight v x r z * u z) (F':=radialRate v u x)
    (Ioo_mem_nhds hr.1 hr.2)
    (Eventually.of_forall fun r => ((weight_cts hv x r).mul hu).aestronglyMeasurable)
    (average_int hv hu x hr.1.le) (rate_cts hv hu x R).aestronglyMeasurable hb hB
    (Eventually.of_forall fun z r _ => rate_deriv v u x z r)

def heightDensity (v : X → ℝ) (g : X → X) (a b : ℝ) (z : X) :=
  affine v a b z * jac (g z)

theorem affine_cts (hv : Continuous v) (a b : ℝ) : Continuous (affine v a b) := by
  unfold affine; fun_prop

theorem Stationary.height_cts (h : Stationary v g) (a b : ℝ) :
    Continuous (heightDensity v g a b) :=
  (affine_cts h.cts a b).mul (jac_cont.comp h.regular)

theorem inDisk {z : X} (hx : ‖x‖ + R ≤ 1) (hz : ‖z-x‖ < R) : ‖z‖ < 1 :=
  by linarith [norm_sub_norm_le z x]

theorem inner_disk {z : X} (hr : 0 < R) (hx : ‖x‖ + R ≤ 1)
    (hz : gap v x z < R^2) : ‖z‖ < 1 := by
  refine inDisk hx ?_
  by_contra! h
  exact hz.not_ge ((pow_le_pow_left₀ hr.le h 2).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem integrated_bound (hs : Stationary v g) (hn : ∀ z, ‖z‖ < 1 → 0 ≤ affine v a b z)
    (hr : 0 < R) (hx : ‖x‖ + R ≤ 1) :
    ((n:ℝ)+4) * average v (heightDensity v g a b) x R ≤
      R * ∫ z, radialRate v (heightDensity v g a b) x R z := by
  have hr' : R ∈ Ioo (0:ℝ) 2 := ⟨hr,by linarith [norm_nonneg x]⟩
  have hu := hs.height_cts a b
  have i₁ := (average_int hs.cts hu x hr.le).const_mul ((n:ℝ)+4)
  have i₂ := (average_deriv hs.cts hu x hr').1.const_mul R
  have tc := cube_test x hr.le hx hs
  have tr := affine_test hs a b (weight_test x hr.le hx hs.gradient hs.regular)
  have i₃ := test_radial_int x hs.cts hs.regular tr
  have i₄ := (test_vertical_int hs.regular tc).const_mul (b/6)
  have h := integral_mono i₁ ((i₂.add i₃).add i₄) (fun z =>
    first_variation_bound v g x z R a b (fun hz => hn z (inner_disk hr hx hz)))
  rw [integral_add' (i₂.add i₃) i₄,integral_add' i₂ i₃] at h
  simp only [integral_const_mul,hs.radial _ _ _ tr,hs.vertical _ _ tc,mul_zero,add_zero] at h
  exact h

open NonLocalLib.Kernel NonLocalLib.Kernel.RadialEnergy

theorem monotonicity (hs : Stationary v g) (hn : ∀ z, ‖z‖ < 1 → 0 ≤ affine v a b z) (x : X) :
    MonotoneOn (fun R => average v (heightDensity v g a b) x R / R^(n+4))
      (Ioo 0 (1-‖x‖)) := by
  let D := average v (heightDensity v g a b) x
  let dD := fun r => ∫ z, radialRate v (heightDensity v g a b) x r z
  let k := ((n+4:ℕ):ℝ)
  have m : MonotoneOn (normalized k D) (Ioo 0 (1-‖x‖)) := by
    apply Frequency.increasing (convex_Ioo _ _)
    intro r hr
    have hr' : r ∈ Ioo (0:ℝ) 2 := ⟨hr.1,by linarith [hr.2,norm_nonneg x]⟩
    have hd : HasDerivAt D (dD r) r := (average_deriv hs.cts (hs.height_cts a b) x hr').2
    refine ⟨_,derivative (dD:=dD) (k:=k) hr.1 hd,?_⟩
    refine mul_nonneg (Real.rpow_pos_of_pos hr.1 _).le (sub_nonneg.mpr ?_)
    have h : k * D r ≤ r * dD r := by
      simp only [k,Nat.cast_add,Nat.cast_ofNat,D,dD]
      exact integrated_bound hs hn hr.1 (by linarith [hr.2])
    rw [div_mul_eq_mul_div,div_le_iff₀ hr.1,mul_comm (dD r)]
    exact h
  intro r hr t ht hrt
  have hi := m hr ht hrt
  simpa only [normalized,k,Real.rpow_neg hr.1.le,Real.rpow_neg ht.1.le,Real.rpow_natCast,
    div_eq_inv_mul,D] using hi

theorem mean_value (hs : Stationary v g) (hn : ∀ z, ‖z‖ < 1 → 0 ≤ affine v a b z)
    (hr : 0 < R) (hx : ‖x‖ + R < 1) :
    R^(n+4) * base n * affine v a b x ≤ average v (heightDensity v g a b) x R := by
  have h := density hs.cts hs.regular (affine_cts hs.cts a b) (hs.gradient x)
  rw [mul_assoc,mul_comm,← le_div_iff₀ (by positivity : 0 < R^(n+4))]
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with r hr₀ hrR
  have hu : R < 1-‖x‖ := by linarith
  exact monotonicity hs hn x ⟨hr₀,lt_trans hrR hu⟩ ⟨hr,hu⟩ (le_of_lt hrR)

#print axioms mean_value

end NonLocalLib.Application.F5.Graph
