module

public import NonLocalLib.Application.F5ReductionLift
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, invertible radial changes and admissible competitors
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

variable {J H : Test n}

def stretch (k δ r : ℝ) := strain δ (r^k) ^ k⁻¹
def squeezeR (k δ r : ℝ) := r * stretch k δ r
def speedR (k δ r : ℝ) := stretch k δ r * angular δ (r^k) / strain δ (r^k)
def leastR (k : ℝ) := (1/2:ℝ)^k⁻¹
def mostR (δ : ℝ) := 2*(1+δ)

theorem strain_pos (hd : 0 < δ) (hq : 0 ≤ q) : 0 < strain δ q :=
  lt_of_lt_of_le (by norm_num) (strain_bounds hd hq).1

theorem angular_pos (hd : 0 < δ) (hq : 0 ≤ q) : 0 < angular δ q :=
  (strain_pos hd hq).trans_le (strain_bounds hd hq).2.1

theorem least_pos (k : ℝ) : 0 < leastR k := by unfold leastR; positivity

theorem shrink_sizes (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    leastR k ≤ stretch k δ r ∧ stretch k δ r ≤ 1 ∧
      stretch k δ r ≤ speedR k δ r ∧ speedR k δ r ≤ mostR δ := by
  have hq : 0 ≤ r^k := by positivity
  obtain ⟨hl,hm,hu⟩ := strain_bounds hd hq
  have hp := strain_pos hd hq
  have hn : strain δ (r^k) ≤ 1 := by
    unfold strain
    exact sub_le_self _ (by positivity)
  have hs : stretch k δ r ≤ 1 := Real.rpow_le_one hp.le hn (by positivity)
  have hc : 0 < stretch k δ r := Real.rpow_pos_of_pos hp _
  refine ⟨Real.rpow_le_rpow (by positivity) hl (by positivity),hs,?_,?_⟩
  · rw [speedR,le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left hm hc.le
  rw [speedR,mostR,div_le_iff₀ hp]
  have h₁ := mul_le_mul hs hu (angular_pos hd hq).le zero_le_one
  nlinarith only [h₁,mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+δ by positivity)]

theorem stretch_pos (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) : 0 < stretch k δ r :=
  (least_pos _).trans_le (shrink_sizes hk hd hr).1

theorem stretch_pow (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    stretch k δ r ^ k = strain δ (r^k) := by
  rw [stretch,← Real.rpow_mul (strain_pos hd (by positivity)).le,inv_mul_cancel₀ hk.ne',
    Real.rpow_one]

#print axioms strain_pos
#print axioms angular_pos
#print axioms least_pos
#print axioms shrink_sizes
#print axioms stretch_pos
#print axioms stretch_pow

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

variable {J H : Test n}

theorem stretch_cont (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    ContinuousAt (stretch k δ) r := by
  have hf : ContinuousAt (fun x : ℝ => x^k) r :=
    continuousAt_id.rpow_const (Or.inr hk.le)
  exact ((strain_deriv hd (Real.rpow_nonneg hr k)).continuousAt.comp (f:=fun x : ℝ => x^k) hf).rpow_const
    (Or.inr (by positivity))

theorem squeeze_cont (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    ContinuousAt (squeezeR k δ) r := continuousAt_id.mul (stretch_cont hk hd hr)

theorem squeeze_d (hk : 0 < k) (hd : 0 < δ) (hr : 0 < r) :
    HasDerivAt (squeezeR k δ) (speedR k δ r) r := by
  have hp := strain_pos hd (show 0 ≤ r^k by positivity)
  have h₁ := Real.hasDerivAt_rpow_const (p:=k) (Or.inl hr.ne')
  have h₂ := (strain_deriv hd (show 0 ≤ r^k by positivity)).comp r h₁
  have h₃ := h₂.rpow_const (p:=k⁻¹) (Or.inl hp.ne')
  convert (hasDerivAt_id' r).mul h₃ using 1
  · rfl
  simp only [Function.comp_apply,speedR,stretch,angular]
  rw [Real.rpow_sub_one hr.ne',Real.rpow_sub_one hp.ne']
  field_simp

theorem squeeze_outer (hk : 0 < k) (hr : 1 ≤ r) (δ : ℝ) :
    stretch k δ r = 1 ∧ squeezeR k δ r = r ∧ speedR k δ r = 1 := by
  obtain ⟨h,_,h'⟩ := strain_zero (δ:=δ) (Real.one_le_rpow hr hk.le)
  simp [squeezeR,speedR,stretch,h,h']

#print axioms stretch_cont
#print axioms squeeze_cont
#print axioms squeeze_d
#print axioms squeeze_outer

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

variable {J H : Test n}

theorem squeeze_between (hk : 0 < k) (hd : 0 < δ) (ha : 0 ≤ a) (hb : a ≤ b) :
    leastR k * (b-a) ≤ squeezeR k δ b-squeezeR k δ a ∧
    squeezeR k δ b-squeezeR k δ a ≤ mostR δ * (b-a) := by
  rcases hb.eq_or_lt with rfl|h
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (squeezeR k δ) (speedR k δ) h
    (fun x hx => (squeeze_cont hk hd (ha.trans hx.1)).continuousWithinAt)
    (fun x hx => squeeze_d hk hd (ha.trans_lt hx.1))
  obtain ⟨hl,_,hm,hu⟩ := shrink_sizes hk hd (ha.trans hc.1.le)
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp ((hl.trans hm).trans_eq he),
    (div_le_iff₀ (sub_pos.mpr h)).mp (he.ge.trans hu)⟩

theorem squeeze_strict (hk : 0 < k) (hd : 0 < δ) : StrictMonoOn (squeezeR k δ) (Ici 0) := by
  intro a ha b _ hab
  apply sub_pos.mp
  exact (mul_pos (least_pos k) (sub_pos.mpr hab)).trans_le
    (squeeze_between hk hd ha hab.le).1

theorem squeeze_bounds (hk : 0 < k) (hd : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    leastR k * |b-a| ≤ |squeezeR k δ b-squeezeR k δ a| ∧
    |squeezeR k δ b-squeezeR k δ a| ≤ mostR δ * |b-a| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg
      (sub_nonneg.mpr ((squeeze_strict hk hd).monotoneOn ha hb h))]
    exact squeeze_between hk hd ha h
  rw [abs_sub_comm b a,abs_sub_comm (squeezeR k δ b),abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr ((squeeze_strict hk hd).monotoneOn hb ha h))]
  exact squeeze_between hk hd hb h

theorem squeeze_onto (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    ∃ a ∈ Ici 0, squeezeR k δ a = r := by
  have hu : 1 ≤ 1+r := by linarith
  have h := intermediate_value_Icc (f:=squeezeR k δ) (show 0 ≤ 1+r by positivity)
    (fun x hx => (squeeze_cont hk hd hx.1).continuousWithinAt)
  obtain ⟨a,ha,he⟩ := h (show r ∈ Icc (squeezeR k δ 0) (squeezeR k δ (1+r)) from by
    rw [(squeeze_outer hk hu δ).2.1,show squeezeR k δ 0 = 0 by simp [squeezeR]]
    exact ⟨hr,by linarith⟩)
  exact ⟨a,ha.1,he⟩

#print axioms squeeze_between
#print axioms squeeze_strict
#print axioms squeeze_bounds
#print axioms squeeze_onto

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

variable {J H : Test n}

def restore (k δ t : ℝ) :=
  if h : ∃ a ∈ Ici 0, squeezeR k δ a = max t 0 then h.choose else 0

def expandR (k δ t : ℝ) := (stretch k δ (restore k δ t))⁻¹
def ratioR (δ q : ℝ) := strain δ q / angular δ q
def radialR (k δ t : ℝ) := ratioR δ ((restore k δ t)^k)

theorem restore_spec (hk : 0 < k) (hd : 0 < δ) (t : ℝ) :
    0 ≤ restore k δ t ∧ squeezeR k δ (restore k δ t) = max t 0 := by
  rw [restore,dite_eq_left (squeeze_onto hk hd (le_max_right t 0))]
  exact (squeeze_onto hk hd (le_max_right t 0)).choose_spec

theorem restore_apply (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    squeezeR k δ (restore k δ r) = r :=
  (restore_spec hk hd r).2.trans (max_eq_left hr)

theorem restore_after (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    restore k δ (squeezeR k δ r) = r :=
  (squeeze_strict hk hd).injOn (restore_spec hk hd _).1 hr
    (restore_apply hk hd (mul_nonneg hr (stretch_pos hk hd hr).le))

theorem restore_dist (hk : 0 < k) (hd : 0 < δ) (a b : ℝ) :
    |restore k δ b-restore k δ a| ≤ (leastR k)⁻¹ * |b-a| := by
  have h := (squeeze_bounds hk hd (restore_spec hk hd a).1 (restore_spec hk hd b).1).1
  rw [(restore_spec hk hd a).2,(restore_spec hk hd b).2] at h
  rw [le_inv_mul_iff₀ (least_pos k)]
  apply h.trans
  rcases le_total b 0 with hb|hb <;> rcases le_total a 0 with ha|ha <;>
    simp only [max_eq_left, max_eq_right, hb, ha] <;> grind

theorem restore_cont (hk : 0 < k) (hd : 0 < δ) : Continuous (restore k δ) := by
  have hp := inv_pos.mpr (least_pos k)
  have hl : LipschitzWith ⟨_,hp.le⟩ (restore k δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,Real.dist_eq]
    exact restore_dist hk hd b a
  exact hl.continuous

#print axioms restore_spec
#print axioms restore_apply
#print axioms restore_after
#print axioms restore_dist
#print axioms restore_cont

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

variable {J H : Test n}

theorem restore_pos (hk : 0 < k) (hd : 0 < δ) (hr : 0 < r) :
    0 < restore k δ r := by
  rcases (restore_spec hk hd r).1.eq_or_lt with h|h
  · have he := restore_apply hk hd hr.le
    rw [← h,squeezeR,zero_mul] at he
    exact (hr.ne he).elim
  exact h

theorem expand_bounds (hk : 0 < k) (hd : 0 < δ) (r : ℝ) :
    1 ≤ expandR k δ r ∧ expandR k δ r ≤ (leastR k)⁻¹ := by
  have hp := (restore_spec hk hd r).1
  have hl := shrink_sizes hk hd hp
  rw [expandR]
  exact ⟨(one_le_inv₀ (stretch_pos hk hd hp)).mpr hl.2.1,
    by simpa [one_div] using one_div_le_one_div_of_le (least_pos k) hl.1⟩

theorem expand_pos (hk : 0 < k) (hd : 0 < δ) (r : ℝ) : 0 < expandR k δ r :=
  zero_lt_one.trans_le (expand_bounds hk hd r).1

theorem restore_eq (hk : 0 < k) (hd : 0 < δ) (hr : 0 ≤ r) :
    restore k δ r = r * expandR k δ r := by
  have hp := stretch_pos hk hd (restore_spec hk hd r).1
  rw [expandR,← div_eq_mul_inv,eq_div_iff hp.ne']
  exact restore_apply hk hd hr

theorem ratio_bounds (hk : 0 < k) (hd : 0 < δ) (r : ℝ) :
    0 < radialR k δ r ∧ radialR k δ r ≤ 1 := by
  have hq := Real.rpow_nonneg (restore_spec hk hd r).1 k
  exact ⟨div_pos (strain_pos hd hq) (angular_pos hd hq),
    (div_le_one (angular_pos hd hq)).mpr (strain_bounds hd hq).2.1⟩

theorem expand_outer (hk : 0 < k) (hd : 0 < δ) (hr : 1 ≤ r) :
    expandR k δ r = 1 ∧ radialR k δ r = 1 := by
  have hm := squeeze_outer hk hr δ
  have hu := restore_after hk hd (zero_le_one.trans hr)
  rw [hm.2.1] at hu
  obtain ⟨h,_,h'⟩ := strain_zero (δ:=δ) (Real.one_le_rpow hr hk.le)
  simp only [expandR,radialR,hu,hm.1,inv_one,ratioR,h,h',div_one, and_self]

#print axioms restore_pos
#print axioms expand_bounds
#print axioms expand_pos
#print axioms restore_eq
#print axioms ratio_bounds
#print axioms expand_outer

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

variable {J H : Test n}

theorem expand_cont (hk : 0 < k) (hd : 0 < δ) : Continuous (expandR k δ) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  exact ((stretch_cont hk hd (restore_spec hk hd r).1).comp
    (f:=restore k δ) (restore_cont hk hd).continuousAt).inv₀
    (stretch_pos hk hd (restore_spec hk hd r).1).ne'

theorem radial_meas (hk : 0 < k) (hd : 0 < δ) : Measurable (radialR k δ) := by
  have h := (restore_cont hk hd).measurable
  unfold radialR ratioR angular strain change
  fun_prop

theorem restore_d (hk : 0 < k) (hd : 0 < δ) (hr : 0 < r) :
    HasDerivAt (restore k δ) (expandR k δ r * radialR k δ r) r := by
  have hp := restore_pos hk hd hr
  have hq := Real.rpow_nonneg hp.le k
  have hu : 0 < speedR k δ (restore k δ r) :=
    (stretch_pos hk hd hp.le).trans_le (shrink_sizes hk hd hp.le).2.2.1
  have hm := HasDerivAt.of_local_left_inverse (restore_cont hk hd).continuousAt
    (squeeze_d hk hd hp) hu.ne' ((lt_mem_nhds hr).mono fun a ha => restore_apply hk hd ha.le)
  convert hm using 1
  rw [speedR,expandR,radialR,ratioR,inv_div]
  ring

theorem expand_d (hk : 0 < k) (hd : 0 < δ) (hr : 0 < r) :
    HasDerivAt (expandR k δ) (expandR k δ r * (radialR k δ r-1)/r) r := by
  have h := (restore_d hk hd hr).div (hasDerivAt_id' r) hr.ne'
  have he : expandR k δ =ᶠ[𝓝 r] fun y => restore k δ y/y :=
    (lt_mem_nhds hr).mono fun y hy => by
      dsimp only
      rw [restore_eq hk hd hy.le,mul_div_cancel_left₀ _ hy.ne']
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  rw [restore_eq hk hd hr.le]
  field_simp

#print axioms expand_cont
#print axioms radial_meas
#print axioms restore_d
#print axioms expand_d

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

variable {J H : Test n}

theorem radial_factor {f : ℝ → ℝ} (ha : 0 ≤ a) (hm : |f b| ≤ M)
    (hl : |b*f b - a*f a| ≤ L * |b-a|) :
    |f b-f a| * a ≤ (L+M)*|b-a| := by
  rw [← show |(f b-f a)*a| = |f b-f a| * a by rw [abs_mul,abs_of_nonneg ha],add_mul]
  rw [show (f b-f a)*a = b*f b-a*f a - f b*(b-a) by ring]
  exact (abs_sub _ _).trans (add_le_add hl
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))))

theorem radial_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → ℝ} (hm : 0 ≤ M) (hu : 0 ≤ L)
    (hb : ∀ r, 0 ≤ r → |f r| ≤ M)
    (hl : ∀ a b, 0 ≤ a → 0 ≤ b → |b*f b-a*f a| ≤ L*|b-a|) :
    LipschitzWith ⟨M+(L+M),by positivity⟩ (fun x : V => f ‖x‖ • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖f ‖x‖ • x - f ‖y‖ • y‖ ≤ (M+(L+M))*‖x-y‖
  have he : f ‖x‖ • x - f ‖y‖ • y =
      f ‖x‖ • (x-y) + (f ‖x‖-f ‖y‖) • y := by rw [smul_sub,sub_smul]; abel
  rw [he,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_right (hb _ (norm_nonneg x)) (norm_nonneg _)) ?_
  exact (radial_factor (norm_nonneg y) (hb _ (norm_nonneg x))
    (hl _ _ (norm_nonneg y) (norm_nonneg x))).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity))

#print axioms radial_factor
#print axioms radial_lipschitz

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

variable {J H : Test n}

def moveR (k δ : ℝ) (x : X) := stretch k δ ‖x‖ • x
def preR (k δ : ℝ) (x : X) := expandR k δ ‖x‖ • x

theorem moveR_lip (hk : 0 < k) (hd : 0 < δ) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (moveR (n:=n) k δ) := by
  have hu : 0 ≤ mostR δ := by unfold mostR; positivity
  refine ⟨_,radial_lipschitz (f:=stretch k δ) zero_le_one hu ?_ ?_⟩
  · intro r hr
    rw [abs_of_pos (stretch_pos hk hd hr)]
    exact (shrink_sizes hk hd hr).2.1
  exact fun _ _ ha hb => (squeeze_bounds hk hd ha hb).2

theorem preR_dist (hk : 0 < k) (hd : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b*expandR k δ b-a*expandR k δ a| ≤ (leastR k)⁻¹ * |b-a| := by
  rw [← restore_eq hk hd ha,← restore_eq hk hd hb]
  exact restore_dist hk hd a b

theorem preR_lip (hk : 0 < k) (hd : 0 < δ) (n : ℕ) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzWith K (preR (n:=n) k δ) := by
  have hu := inv_pos.mpr (least_pos k)
  refine ⟨_,?_,radial_lipschitz (f:=expandR k δ) hu.le hu.le ?_
    (fun _ _ ha hb => preR_dist hk hd ha hb)⟩
  · exact show (0:ℝ) < _ from by positivity
  intro r _
  rw [abs_of_pos (expand_pos hk hd _)]
  exact (expand_bounds hk hd r).2

theorem moveR_after (hk : 0 < k) (hd : 0 < δ) (x : X) :
    moveR k δ (preR k δ x) = x := by
  rw [moveR,preR,norm_smul_of_nonneg (expand_pos hk hd _).le,mul_comm,
    ← restore_eq hk hd (norm_nonneg x),expandR,smul_inv_smul₀
      (stretch_pos hk hd (restore_spec hk hd _).1).ne']

#print axioms moveR_lip
#print axioms preR_dist
#print axioms preR_lip
#print axioms moveR_after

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

variable {J H : Test n}

theorem lipschitz_volume {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → V} {K : ℝ≥0}
    (h : LipschitzWith K f) (D : Set V) :
    μ (f '' D) ≤ (↑K : ℝ≥0∞) ^ Module.finrank ℝ V * μ D := by
  let d := Module.finrank ℝ V
  let ν : Measure V := Measure.hausdorffMeasure (d:ℝ)
  have hh : ν (f '' D) ≤ (↑K : ℝ≥0∞) ^ d * ν D := by
    simpa only [ν,ENNReal.rpow_natCast] using
      (h.hausdorffMeasure_image_le (by positivity : 0 ≤ (d:ℝ)) D)
  have hm := Measure.isAddLeftInvariant_eq_smul μ ν
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ν
  have he (A : Set V) : μ A = (c:ℝ≥0∞) * ν A := by
    change μ A = (c • ν) A
    rw [← hm]
  rw [he,he D,mul_left_comm]
  exact mul_le_mul_right hh _

theorem inverse_map_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {f g : V → V} {K : ℝ≥0}
    (h : LipschitzWith K f) (hg : Measurable g) (hi : Function.RightInverse g f) :
    Measure.map g μ ≤ ((↑K : ℝ≥0∞) ^ Module.finrank ℝ V) • μ := by
  apply Measure.le_iff.mpr
  intro D hd
  rw [Measure.map_apply hg hd,smul_apply,smul_eq_mul]
  apply (measure_mono ?_).trans (lipschitz_volume μ h D)
  intro x hx
  exact ⟨g x,hx,hi x⟩

#print axioms lipschitz_volume
#print axioms inverse_map_le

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

variable {J H : Test n}

theorem warp_kernel {g : X → X} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hs : 0 < s) (h : g x ≠ g y) :
    ‖x-y‖^(-(n:ℝ)-s) ≤ (K:ℝ)^((n:ℝ)+s) * ‖g x-g y‖^(-(n:ℝ)-s) := by
  have hu := hg.dist_le_mul x y
  simp only [dist_eq_norm] at hu
  have hp := norm_sub_pos_iff.mpr h
  have h₁ : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr (fun hx => h (congrArg g hx))
  have h₂ := Real.rpow_le_rpow hp.le hu (show 0 ≤ (n:ℝ)+s by positivity)
  rw [Real.mul_rpow (by positivity) h₁.le] at h₂
  rw [show -(n:ℝ)-s = -((n:ℝ)+s) by ring,Real.rpow_neg h₁.le,Real.rpow_neg hp.le,
    ← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h₂

theorem warp_pairs {g : X → X} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hs : 0 < s) (B E : Set X) (p : X × X) :
    pairs s B (g ⁻¹' E) p ≤ ENNReal.ofReal ((K:ℝ)^((n:ℝ)+s)) *
      pairs s (closure (g '' B)) E (g p.1,g p.2) := by
  by_cases h : g p.1 ∈ E ∧ g p.2 ∉ E ∧ (p.1 ∈ B ∨ p.2 ∈ B)
  · have ht : g p.1 ∈ closure (g '' B) ∨ g p.2 ∈ closure (g '' B) :=
      h.2.2.imp (fun hx => subset_closure (mem_image_of_mem _ hx))
        (fun hy => subset_closure (mem_image_of_mem _ hy))
    have hn : g p.1 ≠ g p.2 := fun he => h.2.1 (he ▸ h.1)
    rw [pairs,indicator_of_mem h,pairs,indicator_of_mem (show
      g p.1 ∈ E ∧ g p.2 ∉ E ∧ (g p.1 ∈ closure (g '' B) ∨ g p.2 ∈ closure (g '' B))
      from ⟨h.1,h.2.1,ht⟩),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (warp_kernel hg hs hn)
  rw [pairs,indicator_of_notMem h]
  exact bot_le

#print axioms warp_kernel
#print axioms warp_pairs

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

variable {J H : Test n}

theorem pair_lipschitz {g : X → X} {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith K (fun p : X × X => (g p.1,g p.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le ((hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (le_max_left _ _) (by positivity))) ((hg.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

theorem warp_finite {f g : X → X} {K M : ℝ≥0} (hf : LipschitzWith M f)
    (hg : LipschitzWith K g) (hi : Function.RightInverse g f)
    (hs : 0 < s) (he : MeasurableSet E) (ha : finiteAction s E) :
    finiteAction s (g ⁻¹' E) := by
  intro B _ hb
  let T (p : X × X) := (g p.1,g p.2)
  let W := pairs s (closure (g '' B)) E
  have ht : Measurable T := (pair_lipschitz hg).continuous.measurable
  have hw : Measurable W := pairMeasurable s isClosed_closure.measurableSet he
  have hm := inverse_map_le pvol (pair_lipschitz hf) ht
    (fun p => Prod.ext (hi p.1) (hi p.2))
  have hc : (∫⁻ p, W (T p) ∂pvol) < ∞ := by
    rw [← lintegral_map hw ht]
    refine lt_of_le_of_lt (lintegral_mono' hm (le_refl W)) ?_
    rw [lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_lt_top (by finiteness)
      (lt_top_iff_ne_top.mpr (ha _ isClosed_closure.measurableSet
        (hg.isBounded_image hb).closure))
  apply lt_top_iff_ne_top.mp
  apply lt_of_le_of_lt (lintegral_mono (warp_pairs hg hs B E))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc

#print axioms pair_lipschitz
#print axioms warp_finite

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

variable {J H : Test n}

def competitor (k δ : ℝ) (E : Set X) := (preR k δ) ⁻¹' E

theorem radial_pair [NeZero n] (hk : 0 < k) (hd : 0 < δ)
    (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E) (hm : minimizes s E) :
    PairIn s (ball 0 1) E (competitor k δ E) ∧ finiteAction s (competitor k δ E) := by
  obtain ⟨K,h₁⟩ := moveR_lip hk hd n
  obtain ⟨L,_,h₂⟩ := preR_lip hk hd n
  have hf := warp_finite h₁ h₂ (moveR_after hk hd) hs he (fun _ _ => finite hs hs' he hm)
  refine ⟨⟨measurableSet_ball,isBounded_ball,he,he.preimage h₂.continuous.measurable,
    ?_,finite hs hs' he hm isBounded_ball,hf _ measurableSet_ball isBounded_ball⟩,hf⟩
  intro x hx
  have h : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
  simp only [competitor,mem_preimage,preR,(expand_outer hk hd h).1,one_smul]

#print axioms radial_pair

end NonLocalLib.Application.F5.Reduction
