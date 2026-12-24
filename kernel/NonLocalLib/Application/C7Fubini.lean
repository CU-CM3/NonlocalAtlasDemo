module

public import NonLocalLib.Application.C7RoundTwo
public import NonLocalLib.Application.F8Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# C7 · a geometric three-point estimate for fractional Korn

Join the two ends of an arbitrary increment h to a ball in the cone,
at distance comparable to ‖h‖/δ. Its two long sides control projections
in the cone. The price is δ² times the full increment on a long side.
-/

namespace NonLocalLib.Application.C7Tripods
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w h z v : E} {r ρ δ : ℝ} {Λ : Set E}

structure Cone (Λ : Set E) : Prop where
  opened : IsOpen Λ
  ray : ∃ x ∈ Λ, x ≠ 0
  scale : ∀ x ∈ Λ, ∀ t : ℝ, 0 < t → t • x ∈ Λ

structure Sector (Λ : Set E) (w : E) (ρ : ℝ) : Prop where
  axis : ‖w‖ = 4
  pos : 0 < ρ
  size : 4*ρ ≤ 1
  cone : ∀ r : ℝ, 0 < r → ∀ z, ‖z-r • w‖ ≤ 4*ρ*r → z ∈ Λ

theorem sector (h : Cone Λ) : ∃ w ρ, Sector Λ w ρ := by
  obtain ⟨x,hx,hx'⟩ := h.ray
  have hp := norm_pos_iff.mpr hx'
  let w := (4/‖x‖) • x
  have hw : w ∈ Λ := h.scale x hx _ (by positivity)
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp h.opened w hw
  let ρ := min ε 1 / 8
  refine ⟨w,ρ,?_,by unfold ρ; positivity,?_,fun r hr z hz => ?_⟩
  · unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hp.ne']
  · unfold ρ
    linarith [min_le_right ε (1:ℝ)]
  have hz' : r⁻¹ • z ∈ ball w ε := by
    rw [mem_ball,dist_eq_norm,show r⁻¹ • z - w = r⁻¹ • (z - r • w) by
      rw [smul_sub, inv_smul_smul₀ hr.ne'], norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ hr]
    have h₀ : 4*ρ < ε := by unfold ρ; linarith [min_le_left ε (1:ℝ)]
    exact hz.trans_lt ((mul_lt_mul_of_pos_right h₀ hr).trans_eq (mul_comm _ _))
  simpa only [smul_inv_smul₀ hr.ne'] using h.scale _ (hb hz') _ hr

private theorem centre (w v : E) (r a : ℝ) (ha : 0 < a) :
    ∃ y : E, ‖y-r • w‖ ≤ 2*a ∧ 2*a*‖v‖ ≤ |⟪v,y⟫| := by
  by_cases hv : v = 0
  · exact ⟨r • w, by simp; positivity, by simp [hv]⟩
  have hp := norm_pos_iff.mpr hv
  let e := (2*a/‖v‖) • v
  have he : ‖e‖ = 2*a := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  have hv' : ⟪v,e⟫ = 2*a*‖v‖ := by
    unfold e
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rcases le_total 0 ⟪v,r • w⟫ with hw|hw
  · refine ⟨r • w + e, by rw [add_sub_cancel_left,he], ?_⟩
    rw [inner_add_right,hv']
    exact (le_add_of_nonneg_left hw).trans (le_abs_self _)
  refine ⟨r • w - e, by rw [sub_right_comm,sub_self,zero_sub,norm_neg,he], ?_⟩
  rw [inner_sub_right,hv']
  exact (show 2*a*‖v‖ ≤ -(⟪v,r • w⟫ - 2*a*‖v‖) by linarith).trans (neg_le_abs _)

structure Long (Λ : Set E) (r : ℝ) (z : E) : Prop where
  mem : z ∈ Λ
  lo : r ≤ ‖z‖
  hi : ‖z‖ ≤ 6*r

private theorem long (hΛ : Sector Λ w ρ) (hr : 0 < r) (hz : ‖z-r • w‖ ≤ 4*ρ*r) :
    Long Λ r z := by
  have hu := hΛ.axis
  have hv : ‖r • w‖ = r*4 := by rw [norm_smul,Real.norm_of_nonneg hr.le,hu]
  have h₀ := mul_le_mul_of_nonneg_right hΛ.size hr.le
  have h₁ := norm_sub_norm_le z (r • w)
  have h₂ := norm_sub_norm_le (r • w) z
  rw [norm_sub_rev] at h₂
  exact ⟨hΛ.cone r hr z hz,by linarith,by linarith⟩

theorem favourable (hΛ : Sector Λ w ρ) (hr : 0 < r) (hh : ‖h‖ ≤ ρ*r) (v : E) :
    ∃ y : E, ∀ z ∈ ball y (ρ*r),
      ρ*r*‖v‖ ≤ |⟪v,z⟫| ∧ Long Λ r z ∧ Long Λ r (z-h) := by
  have ha := mul_pos hΛ.pos hr
  obtain ⟨y,hy,hv⟩ := centre w v r _ ha
  refine ⟨y,fun z hz => ?_⟩
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
  have hb := (abs_real_inner_le_norm v (y-z)).trans (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
  rw [inner_sub_right] at hb
  have ht := norm_sub_le_norm_sub_add_norm_sub z y (r • w)
  rw [norm_sub_rev z y] at ht
  refine ⟨?_,long hΛ hr (by linarith),long hΛ hr ?_⟩
  · have hh' := abs_add_le (⟪v,y⟫-⟪v,z⟫) ⟪v,z⟫
    rw [sub_add_cancel] at hh'
    nlinarith only [hb,hv,hh']
  rw [sub_right_comm]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem bond (u : E → E) (x z : E) :
    ⟪u (x+z)-u x,z⟫ = ‖z‖ * projected u z x := by
  by_cases h : z = 0
  · simp [h]
  rw [projected,real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]

private theorem algebra {a b c x y u v d t : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (h : u*t ≤ |a-b-c|) (ha : a^2 ≤ (6*t)^2*x^2) (hb : b^2 ≤ (6*t)^2*y^2)
    (hc : c^2 ≤ (d*t)^2*v^2) : u^2 ≤ 108*(x^2+y^2+d^2*v^2) := by
  have h₀ := pow_le_pow_left₀ (mul_nonneg hu ht.le) h 2
  rw [sq_abs] at h₀
  have h₁ : (a-b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith only [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (b-c)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  nlinarith only [h₀,h₁,ha,hb,hc,sq_nonneg (d*t*v)]

theorem tripod (u : E → E) (x : E) (hr : 0 < r) (hρ : 0 < ρ) (hh : ‖h‖ = δ*r)
    (hz : Long Λ r z) (hq : Long Λ r (z-h))
    (hv : ρ*r*‖u (x+h)-u x‖ ≤ |⟪u (x+h)-u x,z⟫|) :
    ρ^2 * ‖u (x+h)-u x‖^2 ≤
      108 * (projected u z x^2 + projected u (z-h) (x+h)^2 +
        δ^2 * ‖u (x+h+(z-h))-u (x+h)‖^2) := by
  let p := u (x+z)-u x
  let q := u (x+h+(z-h))-u (x+h)
  have eq : ⟪u (x+h)-u x,z⟫ = ⟪p,z⟫-⟪q,z-h⟫-⟪q,h⟫ := by
    have e : x+h+(z-h) = x+z := by abel
    unfold p q
    rw [e,inner_sub_right]
    simp only [inner_sub_left]
    ring
  rw [eq] at hv
  rw [← mul_pow]
  refine algebra hr (by positivity) ((show ρ*‖u (x+h)-u x‖*r = ρ*r*‖u (x+h)-u x‖ by ring).trans_le hv) ?_ ?_ ?_
  · unfold p
    rw [bond,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.hi 2) (sq_nonneg _)
  · unfold q
    rw [bond,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq.hi 2) (sq_nonneg _)
  have t := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q h) 2
  rw [sq_abs,mul_pow,hh,mul_comm] at t
  exact t

end NonLocalLib.Application.C7Tripods

/-!
# C7 · weighted long sides and integration on a favourable ball
-/

namespace NonLocalLib.Application.C7Weighted
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7 NonLocalLib.Application.C7Tripods
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {w h z : E} {s r ρ δ : ℝ} {Λ : Set E}
    {k : E → ℝ}

def power (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ) :=
  (Module.finrank ℝ E:ℝ)+2*s

def radial (s : ℝ) (h : E) := 1 / ‖h‖ ^ power E s

def full (s : ℝ) (u : E → E) (h x : E) :=
  radial s h * ‖u (x+h)-u x‖^2

def coneCost (k : E → ℝ) (u : E → E) (h x : E) :=
  k h * projected u h x ^ 2

def factor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ) :=
  (6:ℝ) ^ power E s * (6:ℝ) ^ Module.finrank ℝ E

omit [FiniteDimensional ℝ E] in
theorem radial_nonneg (s : ℝ) (x : E) : 0 ≤ radial s x := by
  unfold radial
  positivity

omit [FiniteDimensional ℝ E] in
theorem full_nonneg (s : ℝ) (u : E → E) (h x : E) : 0 ≤ full s u h x :=
  mul_nonneg (radial_nonneg _ _) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem factor_pos (s : ℝ) : 0 < factor E s := by
  unfold factor
  positivity

omit [FiniteDimensional ℝ E] in
private theorem side (hs : 0 < s) (hd : 0 < δ) (hr : 0 < r)
    (hh : ‖h‖ = δ*r) (hz : Long Λ r z) :
    δ ^ power E s * radial s h / r^Module.finrank ℝ E ≤
      factor E s * (radial s z / ‖z‖^Module.finrank ℝ E) := by
  have hp : 0 < power E s := by unfold power; positivity
  have h₁ := Real.rpow_le_rpow (norm_nonneg z) hz.hi hp.le
  have h₂ := pow_le_pow_left₀ (norm_nonneg z) hz.hi (Module.finrank ℝ E)
  rw [Real.mul_rpow (by norm_num) hr.le] at h₁
  rw [mul_pow] at h₂
  have hz' := hr.trans_le hz.lo
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [radial, hh, Real.mul_rpow hd.le hr.le, radial, factor]
  field_simp
  nlinarith only [h₃]

omit [FiniteDimensional ℝ E] in
private theorem transfer (hs : 0 < s) (hd : 0 < δ) (hr : 0 < r)
    (hh : ‖h‖ = δ*r) (hz : Long Λ r z) (a : ℝ) (hk : radial s z ≤ k z) :
    δ ^ power E s * radial s h / r^Module.finrank ℝ E * a^2 ≤
      factor E s * (k z * a^2 / ‖z‖^Module.finrank ℝ E) := by
  refine (mul_le_mul_of_nonneg_right (side hs hd hr hh hz) (sq_nonneg _)).trans ?_
  rw [mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (by positivity)) (factor_pos s).le

omit [FiniteDimensional ℝ E] in
theorem weighted (u : E → E) (x : E) (hs : 0 < s) (hd : 0 < δ) (hr : 0 < r)
    (hρ : 0 < ρ) (hh : ‖h‖ = δ*r) (hk : ∀ a ∈ Λ, radial s a ≤ k a)
    (hz : Long Λ r z) (hq : Long Λ r (z-h))
    (hv : ρ*r*‖u (x+h)-u x‖ ≤ |⟪u (x+h)-u x,z⟫|) :
    δ^power E s * ρ^2 * full s u h x / r^Module.finrank ℝ E ≤
      (108*factor E s) * (coneCost k u z x / ‖z‖^Module.finrank ℝ E +
        coneCost k u (z-h) (x+h) / ‖z-h‖^Module.finrank ℝ E +
        δ^2 * (full s u (z-h) (x+h) / ‖z-h‖^Module.finrank ℝ E)) := by
  let a := δ^power E s * radial s h / r^Module.finrank ℝ E
  have ha : 0 ≤ a := by unfold a radial; positivity
  have H := mul_le_mul_of_nonneg_left (tripod u x hr hρ hh hz hq hv) ha
  have h₁ := transfer hs hd hr hh hz (projected u z x) (hk _ hz.mem)
  have h₂ := transfer hs hd hr hh hq (projected u (z-h) (x+h)) (hk _ hq.mem)
  have h₃ := transfer (k := radial s) hs hd hr hh hq ‖u (x+h+(z-h))-u (x+h)‖ le_rfl
  unfold full coneCost
  calc
    _ = a * (ρ^2 * ‖u (x+h)-u x‖^2) := by unfold a; ring
    _ ≤ _ := H
    _ ≤ _ := by
      unfold a
      nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg δ)]

end NonLocalLib.Application.C7Weighted

/-!
# C7 · a conic averaging estimate

The long sides have length at least that of the original shift.
A common lower cutoff ε therefore survives the averaging.
-/

namespace NonLocalLib.Application.C7Integrate
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7 NonLocalLib.Application.C7Tripods
open NonLocalLib.Application.C7Weighted
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {w h z : E} {s r ρ δ ε : ℝ} {Λ : Set E}
    {k : E → ℝ} {u : E → E}

local notation "d" => Module.finrank ℝ E

def cut (ε : ℝ) (F : E → E → ℝ) (h x : E) :=
  if ε ≤ ‖h‖ then ENNReal.ofReal (F h x) else 0

def tube (ε δ : ℝ) (F : E → E → ℝ) (h x z : E) :=
  if ‖h‖ ≤ δ*‖z‖ then cut ε F z x / ENNReal.ofReal (‖z‖^d) else 0

def slice (ε δ : ℝ) (F : E → E → ℝ) (h x : E) :=
  ∫⁻ z, tube ε δ F h x z

def coeff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (ρ : ℝ) :=
  volume.real (ball (0:E) 1) * ρ ^ Module.finrank ℝ E * ρ^2

theorem pos (hρ : 0 < ρ) : 0 < coeff E ρ := by
  have hp := ENNReal.toReal_pos (measure_ball_pos volume (0:E) one_pos).ne'
    measure_ball_lt_top.ne
  unfold coeff Measure.real
  positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem tube_eq (F : E → E → ℝ) (hx : ε ≤ ‖h‖) (hd : δ ≤ 1)
    (hd' : 0 < δ) (hr : 0 < r) (hh : ‖h‖ = δ*r) (hz : Long Λ r z) (x : E) :
    tube ε δ F h x z = ENNReal.ofReal (F z x / ‖z‖^d) := by
  have hb : ‖h‖ ≤ δ * ‖z‖ := by
    rw [hh]
    exact mul_le_mul_of_nonneg_left hz.lo hd'.le
  have hc : ε ≤ ‖z‖ := hx.trans (hb.trans (mul_le_of_le_one_left (norm_nonneg _) hd))
  rw [tube, ite_eq_left hb, cut, ite_eq_left hc, ENNReal.ofReal_div_of_pos (pow_pos (hr.trans_le hz.lo) _)]

omit [FiniteDimensional ℝ E] in
theorem meas_tube {F : E → E → ℝ} (hm : Measurable (Function.uncurry F))
    (ε δ : ℝ) (h x : E) : Measurable (tube ε δ F h x) := by
  have hm' : Measurable (fun z => F z x) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hc : Measurable (fun z => cut ε F z x) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id.norm)
      hm'.ennreal_ofReal measurable_const
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id.norm))
    (hc.div ((measurable_id.norm.pow_const d).ennreal_ofReal)) measurable_const

theorem point [Nontrivial E] (hΛ : Sector Λ w ρ) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ ρ) (he : 0 < ε)
    (hu : Measurable u) (hk : Measurable k) (h₀ : ∀ z, 0 ≤ k z)
    (hk' : ∀ z ∈ Λ, radial s z ≤ k z) (h x : E) :
    ENNReal.ofReal (δ^power E s * coeff E ρ) * cut ε (full s u) h x ≤
      ENNReal.ofReal (108*factor E s) * (slice ε δ (coneCost k u) h x +
        slice ε δ (coneCost k u) h (x+h) +
        ENNReal.ofReal (δ^2) * slice ε δ (full s u) h (x+h)) := by
  by_cases hx : ε ≤ ‖h‖
  · have hρ := hΛ.pos
    have hd₁ : δ ≤ 1 := by linarith [hΛ.size]
    let r := ‖h‖ / δ
    have hr : 0 < r := div_pos (he.trans_le hx) hd
    have hh : ‖h‖ = δ*r := (mul_div_cancel₀ _ hd.ne').symm
    obtain ⟨y,hy⟩ := favourable hΛ hr (show ‖h‖ ≤ ρ*r by
      rw [hh]; exact mul_le_mul_of_nonneg_right hd' hr.le) (u (x+h)-u x)
    have H : ENNReal.ofReal (δ^power E s * coeff E ρ) * cut ε (full s u) h x =
        ∫⁻ _ : E in ball y (ρ*r),
          ENNReal.ofReal (δ^power E s * ρ^2 * full s u h x / r^d) := by
      rw [setLIntegral_const, ← ofReal_measureReal measure_ball_lt_top.ne,
        ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
        Measure.addHaar_real_closedBall volume y (mul_pos hρ hr).le,
        cut, ite_eq_left hx, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pos hρ).le),
        ← ENNReal.ofReal_mul (by
          have hv := full_nonneg s u h x
          positivity)]
      congr 1
      unfold coeff
      rw [mul_pow]
      field_simp
    have hg : Measurable (Function.uncurry (coneCost k u)) := by
      unfold Function.uncurry coneCost projected
      fun_prop
    let P := tube ε δ (coneCost k u)
    let F := tube ε δ (full s u)
    have T (x : E) : slice ε δ (coneCost k u) h x = ∫⁻ z, P h x (z-h) :=
      (lintegral_sub_right_eq_self (P h x) h).symm
    have U : slice ε δ (full s u) h (x+h) = ∫⁻ z, F h (x+h) (z-h) :=
      (lintegral_sub_right_eq_self (F h (x+h)) h).symm
    have hm : Measurable (fun z => P h x z + P h (x+h) (z-h)) :=
      (meas_tube hg _ _ _ _).add ((meas_tube hg _ _ _ _).comp (measurable_id.sub_const _))
    rw [H,T (x+h),U,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change _ ≤ _ * (((∫⁻ z, P h x z) + _) + _)
    rw [← lintegral_add_left (meas_tube hg _ _ _ _), ← lintegral_add_left hm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral (ball y (ρ*r)) _)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    obtain ⟨hv,hz',hq⟩ := hy z hz
    unfold P F
    rw [tube_eq _ hx hd₁ hd hr hh hz', tube_eq _ hx hd₁ hd hr hh hq,
      tube_eq _ hx hd₁ hd hr hh hq, ← ENNReal.ofReal_mul (sq_nonneg δ)]
    have hg' (a b : E) : 0 ≤ coneCost k u a b := mul_nonneg (h₀ _) (sq_nonneg _)
    have hf' := full_nonneg s u (z-h) (x+h)
    rw [← ENNReal.ofReal_add (by have := hg' z x; positivity)
        (by have := hg' (z-h) (x+h); positivity),
      ← ENNReal.ofReal_add (by
        have := hg' z x
        have b := hg' (z-h) (x+h)
        positivity) (by positivity),
      ← ENNReal.ofReal_mul (by have := factor_pos (E := E) s; positivity)]
    exact ENNReal.ofReal_le_ofReal (weighted u x hs hd hr hρ hh hk' hz' hq hv)
  simp [cut,hx]

end NonLocalLib.Application.C7Integrate

/-!
# C7 · change of variables in the tripod estimate

The integration in h contributes the volume of a ball of radius δ‖z‖.
This removes the factor ‖z‖ to the power of the dimension without loss
at small z and leaves the crucial power δ² relative to the energy.
-/

namespace NonLocalLib.Application.C7Fubini
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7 NonLocalLib.Application.C7Tripods
open NonLocalLib.Application.C7Weighted NonLocalLib.Application.C7Integrate
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {w h z : E} {s r ρ δ ε : ℝ} {Λ : Set E}
    {k : E → ℝ} {u : E → E} {F : E → E → ℝ}

local notation "d" => Module.finrank ℝ E
local notation "V" => volume.real (ball (0:E) 1)

def energy (F : E → E → ℝ) := ∫⁻ h, ∫⁻ x, ENNReal.ofReal (F h x)
def truncated (ε : ℝ) (F : E → E → ℝ) := ∫⁻ h, ∫⁻ x, cut ε F h x

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem meas_cut (hm : Measurable (Function.uncurry F)) (ε : ℝ) :
    Measurable (Function.uncurry (cut ε F)) := by
  have h := hm.ennreal_ofReal
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst.norm)
    h measurable_const

omit [FiniteDimensional ℝ E] in
theorem meas_generic {A : Type*} [MeasurableSpace A] (hm : Measurable (Function.uncurry F))
    (ε δ : ℝ) {p q r : A → E} (hp : Measurable p) (hq : Measurable q) (hr : Measurable r) :
    Measurable (fun a => tube ε δ F (p a) (q a) (r a)) := by
  have h := (meas_cut hm ε).comp (hr.prodMk hq)
  exact Measurable.ite (measurableSet_le hp.norm (measurable_const.mul hr.norm))
    (h.div ((hr.norm.pow_const d).ennreal_ofReal)) measurable_const

theorem meas_slice (hm : Measurable (Function.uncurry F)) (ε δ : ℝ) :
    Measurable (Function.uncurry (slice ε δ F)) := by
  have h : Measurable (fun a : (E × E) × E => tube ε δ F a.1.1 a.1.2 a.2) :=
    meas_generic hm ε δ measurable_fst.fst measurable_fst.snd measurable_snd
  exact h.lintegral_prod_right'

theorem slice_swap (hm : Measurable (Function.uncurry F)) (ε δ : ℝ) :
    (∫⁻ h, ∫⁻ x, slice ε δ F h x) = ∫⁻ z, ∫⁻ x, ∫⁻ h, tube ε δ F h x z := by
  rw [lintegral_lintegral_swap (f := slice ε δ F) (meas_slice hm ε δ).aemeasurable,
    lintegral_lintegral_swap (f := fun z x : E => ∫⁻ h, tube ε δ F h x z) ?_]
  · refine lintegral_congr fun x => ?_
    exact lintegral_lintegral_swap (f := fun h z : E => tube ε δ F h x z)
      (meas_generic hm ε δ measurable_fst measurable_const measurable_snd).aemeasurable
  exact (Measurable.lintegral_prod_right' (meas_generic hm ε δ measurable_snd
    measurable_fst.snd measurable_fst.fst)).aemeasurable

theorem tube_mass (F : E → E → ℝ) (ε : ℝ) (hd : 0 < δ) (x z : E) (hz : z ≠ 0) :
    (∫⁻ h, tube ε δ F h x z) = ENNReal.ofReal (δ^d * V) * cut ε F z x := by
  have hn := norm_pos_iff.mpr hz
  have he (h : E) : tube ε δ F h x z =
      (closedBall (0:E) (δ*‖z‖)).indicator
        (fun _ => cut ε F z x / ENNReal.ofReal (‖z‖^d)) h := by
    simp only [tube,indicator,mem_closedBall, dist_zero_right]
  simp_rw [he]
  rw [lintegral_indicator_const measurableSet_closedBall,
    ← ofReal_measureReal measure_closedBall_lt_top.ne,
    Measure.addHaar_real_closedBall volume _ (mul_pos hd hn).le, mul_pow,
    mul_right_comm (δ^d), ENNReal.ofReal_mul (mul_nonneg (by positivity) measureReal_nonneg),
    mul_comm (ENNReal.ofReal (δ^d*V)), ← mul_assoc,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hn d)).ne' ENNReal.ofReal_ne_top, mul_comm]

theorem average_eq [Nontrivial E] (hm : Measurable (Function.uncurry F))
    (ε : ℝ) (hd : 0 < δ) :
    (∫⁻ h, ∫⁻ x, slice ε δ F h x) = ENNReal.ofReal (δ^d * V) * truncated ε F := by
  rw [slice_swap hm,truncated,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne _ (0:E)] with z hz
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => tube_mass F ε hd x z hz

theorem shift_average (F : E → E → ℝ) (ε δ : ℝ) :
    ∀ h : E, (∫⁻ x, slice ε δ F h (x+h)) = ∫⁻ x, slice ε δ F h x :=
  fun h => lintegral_add_right_eq_self (slice ε δ F h) h

theorem cone_meas (hu : Measurable u) (hk : Measurable k) :
    Measurable (Function.uncurry (coneCost k u)) := by
  unfold Function.uncurry coneCost projected
  fun_prop

theorem full_meas (s : ℝ) (hu : Measurable u) :
    Measurable (Function.uncurry (full s u)) := by
  unfold Function.uncurry full radial
  fun_prop

theorem integrate [Nontrivial E] (hΛ : Sector Λ w ρ) (hs : 0 < s)
    (hd : 0 < δ) (hd' : δ ≤ ρ) (he : 0 < ε) (hu : Measurable u)
    (hk : Measurable k) (h₀ : ∀ z, 0 ≤ k z) (hk' : ∀ z ∈ Λ, radial s z ≤ k z) :
    ENNReal.ofReal (δ^power E s * coeff E ρ) * truncated ε (full s u) ≤
      ENNReal.ofReal (108*factor E s) * (ENNReal.ofReal (δ^d * V) * truncated ε (coneCost k u) +
        ENNReal.ofReal (δ^d * V) * truncated ε (coneCost k u) + ENNReal.ofReal (δ^2) *
          (ENNReal.ofReal (δ^d * V) * truncated ε (full s u))) := by
  let P := slice ε δ (coneCost k u)
  let F := slice ε δ (full s u)
  have hp := meas_slice (cone_meas hu hk) ε δ
  have hm (h : E) : Measurable (P h) := hp.comp (measurable_const.prodMk measurable_id)
  have hi (h : E) : ENNReal.ofReal (δ^power E s * coeff E ρ) *
        (∫⁻ x, cut ε (full s u) h x) ≤ ENNReal.ofReal (108*factor E s) *
        (((∫⁻ x, P h x)+(∫⁻ x, P h x)) + ENNReal.ofReal (δ^2) * (∫⁻ x, F h x)) := by
    have ha : Measurable (fun x => P h x + P h (x+h)) :=
      (hm h).add ((hm h).comp (measurable_id.add_const h))
    have H := lintegral_mono (μ := volume) (point hΛ hs hd hd' he hu hk h₀ hk' h)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left ha,
      lintegral_add_left (hm h),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
    simpa only [P,F,shift_average] using H
  have H := lintegral_mono (μ := volume) hi
  have hP : Measurable (fun h => ∫⁻ x, P h x) := hp.lintegral_prod_right
  have hh : Measurable (fun h => (∫⁻ x, P h x)+(∫⁻ x, P h x)) := hP.add hP
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hh,
    lintegral_add_left hP,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  unfold P F at H
  rw [average_eq (cone_meas hu hk) ε hd,average_eq (full_meas s hu) ε hd] at H
  exact H

end NonLocalLib.Application.C7Fubini
