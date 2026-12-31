module

public import NonLocalLib.Application.F5RadiusScaling
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, differentiating with a smooth radial cutoff
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {m z : ℝ}

def smoothCut (m k z r : ℝ) := (1 - factor m k ((z/r)^k)) / r^m
def smoothRate (m k z r : ℝ) := m / (r^m * r) * (gain m k ((z/r)^k) - 1)

theorem ratio_derivative (hz : 0 ≤ z) (hr : 0 < r) (hk : 0 < k) :
    HasDerivAt (fun a : ℝ => (z/a)^k) (-k * (z/r)^k / r) r := by
  rcases hz.eq_or_lt with he|hz
  · subst z
    simpa [Real.zero_rpow hk.ne'] using hasDerivAt_const r (0:ℝ)
  have h : HasDerivAt (fun a : ℝ => z/a) ((0*r-z*1)/r^2) r :=
    (hasDerivAt_const r z).div (hasDerivAt_id' r) hr.ne'
  convert h.rpow_const (p:=k) (Or.inl (div_pos hz hr).ne') using 1
  rw [Real.rpow_sub_one (div_pos hz hr).ne']
  field_simp
  ring

theorem factor_derivative (m k : ℝ) (hq : 0 ≤ q) :
    HasDerivAt (factor m k) (change 1 q * (m/k) * (factor m k q / strain 1 q)) q := by
  unfold factor
  simpa only [Real.rpow_sub_one (strain_pos zero_lt_one hq).ne'] using
    (strain_deriv zero_lt_one hq).rpow_const (p:=m/k)
      (Or.inl (strain_pos zero_lt_one hq).ne')

theorem smooth_derivative (m : ℝ) (hk : 0 < k) (hz : 0 ≤ z) (hr : 0 < r) :
    HasDerivAt (smoothCut m k z) (smoothRate m k z r) r := by
  have hq := Real.rpow_nonneg (div_nonneg hz hr.le) k
  have hf := (factor_derivative m k hq).comp r (ratio_derivative hz hr hk)
  have hd := (hasDerivAt_id' r).rpow_const (p:=m) (Or.inl hr.ne')
  have hp := Real.rpow_pos_of_pos hr m
  have h := (hf.const_sub 1).div hd hp.ne'
  convert h using 1
  · rfl
  dsimp only [smoothRate,gain,angular,Function.comp_apply]
  rw [Real.rpow_sub_one hr.ne']
  have hs := strain_pos zero_lt_one hq
  field_simp
  ring

#print axioms ratio_derivative
#print axioms factor_derivative
#print axioms smooth_derivative

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {m z : ℝ}

theorem rate_bound (hm : 0 < m) (hk : 0 < k) (hz : 0 ≤ z) (ha : 0 < a)
    (hr : a ≤ r) : |smoothRate m k z r| ≤ m / (a^m*a) * 4 := by
  have h := ha.trans_le hr
  obtain ⟨hl,hu⟩ := gain_bounds hm hk (Real.rpow_nonneg (div_nonneg hz h.le) k)
  rw [smoothRate,abs_mul,abs_of_pos (show 0 < m / (r^m*r) by positivity)]
  have hh : a^m*a ≤ r^m*r :=
    mul_le_mul (Real.rpow_le_rpow ha.le hr hm.le) hr ha.le (by positivity)
  exact mul_le_mul (div_le_div_of_nonneg_left hm.le (by positivity) hh)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)

theorem smooth_bound (hm : 0 < m) (hk : 0 < k) (hz : 0 ≤ z) (hr : 0 < r) :
    0 ≤ smoothCut m k z r ∧ smoothCut m k z r ≤ 1 / r^m := by
  obtain ⟨hl,hu⟩ := factor_limits hm hk (Real.rpow_nonneg (div_nonneg hz hr.le) k)
  exact ⟨div_nonneg (sub_nonneg.mpr hu) (by positivity),
    div_le_div_of_nonneg_right (sub_le_self _ hl.le) (by positivity)⟩

theorem smooth_meas (m k r : ℝ) :
    Measurable (fun p : Z => smoothCut m k (shell p) r * plate s E R p) ∧
    Measurable (fun p : Z => smoothRate m k (shell p) r * plate s E R p) := by
  have h := (shell_cont n).measurable
  have hv := plate_meas s E R
  unfold smoothCut factor smoothRate gain factor angular strain change
  constructor <;> fun_prop

theorem cut_mem (hm : 0 < m) (hk : 0 < k) (hr : 0 < r)
    (hi : Integrable (plate s E R) πx) :
    Integrable (fun p => smoothCut m k (shell p) r * plate s E R p) πx := by
  refine (hi.const_mul (1/r^m)).mono_nonneg
    (smooth_meas m k r).1.aestronglyMeasurable ?_ ?_
  · exact ae_of_all _ fun p => mul_nonneg (smooth_bound hm hk (shell_nn p) hr).1
      (plate_nonneg _ _ _ p)
  exact ae_of_all _ fun p => mul_le_mul_of_nonneg_right
    (smooth_bound hm hk (shell_nn p) hr).2 (plate_nonneg _ _ _ p)

#print axioms rate_bound
#print axioms smooth_bound
#print axioms smooth_meas
#print axioms cut_mem

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

def smoothed (s : ℝ) (E : Set X) (R k r : ℝ) :=
  ∫ p, smoothCut (dimWeight n s) k (shell p) r * plate s E R p ∂πx

def smoothedD (s : ℝ) (E : Set X) (R k r : ℝ) :=
  ∫ p, smoothRate (dimWeight n s) k (shell p) r * plate s E R p ∂πx

theorem smoothed_derivative [NeZero n] (hs' : s < 1) (hk : 0 < k) (hr : 0 < r)
    (hi : Integrable (plate s E R) πx) :
    HasDerivAt (smoothed s E R k) (smoothedD s E R k r) r := by
  let m := dimWeight n s
  have hm : 0 < m := weight_pos hs'
  let U := fun a (p : Z) => smoothCut m k (shell p) a * plate s E R p
  let V := fun a (p : Z) => smoothRate m k (shell p) a * plate s E R p
  let C := m / ((r/2)^m*(r/2)) * 4
  have hh : Ioi (r/2) ∈ 𝓝 r := lt_mem_nhds (half_lt_self hr)
  have h : ∀ᵐ p ∂πx, ∀ a ∈ Ioi (r/2), ‖V a p‖ ≤ C * plate s E R p := by
    filter_upwards with p a ha
    dsimp only [V]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (plate_nonneg s E R p)]
    exact mul_le_mul_of_nonneg_right (rate_bound hm hk (shell_nn p) (half_pos hr)
      (le_of_lt ha)) (plate_nonneg s E R p)
  have hd : ∀ᵐ p ∂πx, ∀ a ∈ Ioi (r/2), HasDerivAt (fun b => U b p) (V a p) a := by
    filter_upwards with p a ha
    exact (smooth_derivative m hk (shell_nn p) ((half_pos hr).trans ha)).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=U) (F':=V) hh
    (Eventually.of_forall fun a => (smooth_meas m k a).1.aestronglyMeasurable)
    (cut_mem hm hk hr hi) (smooth_meas m k r).2.aestronglyMeasurable h
    (hi.const_mul C) hd).2

theorem gain_remove {m : ℝ} (hr : 0 < r) (hb : r ≤ R) (hk : 0 < k) (p : Z) :
    (gain m k ((shell p/r)^k)-1) * plate s E R p =
      (gain m k ((shell p/r)^k)-1) * plate s E r p := by
  rcases le_total (shell p) r with h|h
  · simp [plate,h,h.trans hb]
  have hg := (gain_exterior (Real.one_le_rpow ((one_le_div hr).mpr h) hk.le) m k).2
  rw [hg,sub_self,zero_mul,zero_mul]

#print axioms smoothed_derivative
#print axioms gain_remove

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

theorem smoothed_nonneg [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 R) E)
    (hk : 0 < k) (hr : 0 < r) (hb : r ≤ R) :
    0 ≤ smoothedD s E R k r := by
  let m := dimWeight n s
  let G := fun p : Z => gain m k ((shell p/r)^k)
  have h := weight_pos (n:=n) hs'
  have hi := plate_integrable hs he (shrink measurableSet_ball he hm (ball_subset_ball hb)).1
  have hG : Measurable G := (gain_meas _ _).comp
    (((shell_cont n).measurable.div_const r).pow_const k)
  have hz (p : Z) := gain_bounds h hk (Real.rpow_nonneg
    (div_nonneg (shell_nn p) hr.le) k)
  have hj : Integrable (fun p => G p * plate s E r p) πx :=
    (hi.const_mul 4).mono_nonneg (hG.mul (plate_meas _ _ _)).aestronglyMeasurable
      (ae_of_all _ fun p => mul_nonneg (hz p).1 (plate_nonneg _ _ _ _))
      (ae_of_all _ fun p => mul_le_mul_of_nonneg_right (hz p).2 (plate_nonneg _ _ _ _))
  have heq (p : Z) : smoothRate m k (shell p) r * plate s E R p =
      m / (r^m*r) * (G p * plate s E r p - plate s E r p) := by
    rw [smoothRate,mul_assoc,gain_remove hr hb hk,sub_mul,one_mul]
  change 0 ≤ ∫ p, smoothRate m k (shell p) r * plate s E R p ∂πx
  simp_rw [heq]
  rw [integral_const_mul,integral_sub hj hi]
  exact mul_nonneg (div_nonneg h.le (by positivity))
    (sub_nonneg.mpr (radius_gain hs hs' he hm hk hr hb))

theorem smoothed_mono [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 R) E)
    (hk : 0 < k) : MonotoneOn (smoothed s E R k) (Ioo 0 R) := by
  have hd (r : ℝ) (hr : 0 < r) :=
    smoothed_derivative hs' hk hr (plate_integrable hs he hm.1)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f':=smoothedD s E R k) (convex_Ioo 0 R)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt)
    (fun _ hx => smoothed_nonneg hs hs' he hm hk (interior_subset hx).1
      (interior_subset hx).2.le)

#print axioms smoothed_nonneg
#print axioms smoothed_mono

end NonLocalLib.Application.F5.Reduction
