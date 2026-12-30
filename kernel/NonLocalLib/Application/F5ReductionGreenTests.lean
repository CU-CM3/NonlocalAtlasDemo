module

public import NonLocalLib.Application.F5ReductionRayCosts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, kernel estimates for layer tests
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

/-- A bounded trace test, with classical derivatives away from zero
height. Only fixed positive-height sections need be measurable. -/
structure Test (n : ℕ) where
  val : Space n → ℝ → ℝ
  dx : Space n → ℝ → Space n
  dt : Space n → ℝ → ℝ
  meas : ∀ t > 0, Measurable (fun x => val x t) ∧
    Measurable (fun x => dx x t) ∧ Measurable (fun x => dt x t)
  line : ∀ (y v : Space n) (t : ℝ), 0 < t →
    HasDerivAt (fun u => val (y+u • v) u) (⟪dx (y+t • v) t,v⟫ + dt (y+t • v) t) t
  slab : ∀ a > (0:ℝ), ∀ b > (0:ℝ), ∃ M > (0:ℝ), ∀ x t, t ∈ Icc a b →
    |val x t| ≤ M ∧ ‖dx x t‖ ≤ M ∧ |dt x t| ≤ M

def Test.localIn (J : Test n) (B : Set X) : Prop :=
  ∀ x ∉ B, ∀ t > 0, J.val x t = 0 ∧ J.dx x t = 0 ∧ J.dt x t = 0

def Test.dot (J : Test n) (s : ℝ) (E : Set X) (x : X) (t : ℝ) :=
  t^(1-s) * (⟪J.dx x t,gradX s E x t⟫ + J.dt x t * gradT s E x t)

def Test.flux (J : Test n) (s : ℝ) (E : Set X) (t : ℝ) :=
  ∫ x, t^(1-s) * gradT s E x t * J.val x t

theorem Test.vertical (J : Test n) (ht : 0 < t) (x : X) :
    HasDerivAt (fun z => J.val x z) (J.dt x t) t := by
  simpa using J.line x 0 t ht

theorem Test.fixed (J : Test n) (ht : 0 < t) :
    ∃ M > (0:ℝ), ∀ x, |J.val x t| ≤ M ∧ ‖J.dx x t‖ ≤ M ∧ |J.dt x t| ≤ M := by
  obtain ⟨M,hp,h⟩ := J.slab t ht t ht
  exact ⟨M,hp,fun x => h x t ⟨le_rfl,le_rfl⟩⟩

#print axioms Test.vertical
#print axioms Test.fixed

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

variable {J : Test n}

def bulk (s t : ℝ) (z : X) := (t^2+‖z‖^2)^((-(n:ℝ)-s)/2)
def lever (s : ℝ) (v : X) := liftWeight s v / (1+‖v‖^2)

theorem poisson_bulk (s t : ℝ) (x : X) : poissonAt s t x = t^s * bulk s t x := rfl

theorem bulk_d (s : ℝ) (ht : 0 < t) (z : X) :
    HasDerivAt (fun a => bulk s a z)
      (-(((n:ℝ)+s) * t / (t^2+‖z‖^2)) * bulk s t z) t := by
  have h := (hasDerivAt_pow 2 t).add_const (‖z‖^2)
  have he : 0 < t^2+‖z‖^2 := by positivity
  convert h.rpow_const (p:=(-(n:ℝ)-s)/2) (Or.inl he.ne') using 1
  · rfl
  unfold bulk
  rw [Real.rpow_sub_one he.ne']
  push_cast
  ring

theorem bulk_pos (s : ℝ) (ht : 0 < t) (x : X) : 0 < bulk s t x := by
  unfold bulk
  positivity

theorem bulk_mono (hs : 0 < s) (ha : 0 < a) (ht : a ≤ t) (x : X) :
    bulk s t x ≤ bulk s a x := by
  unfold bulk
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem bulk_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (y : X) :
    Integrable (fun x => bulk s t (x-y)) vol := by
  refine ((poisson_int hs ht y).const_mul (t^s)⁻¹).congr (ae_of_all _ fun x => ?_)
  simp only [poisson_bulk]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem lever_pos (v : X) (s : ℝ) : 0 < lever s v := by
  unfold lever liftWeight
  positivity

#print axioms poisson_bulk
#print axioms bulk_d
#print axioms bulk_pos
#print axioms bulk_mono
#print axioms bulk_int
#print axioms lever_pos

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

variable {J : Test n}

def Test.plumb (J : Test n) (s : ℝ) (y : X) (t : ℝ) (x : X) :=
  bulk s t (x-y) * J.val x t

def Test.plumbD (J : Test n) (s : ℝ) (y : X) (t : ℝ) (x : X) :=
  bulk s t (x-y) * (J.dt x t - (((n:ℝ)+s)*t/(t^2+‖x-y‖^2)) * J.val x t)

def Test.slant (J : Test n) (s : ℝ) (y : X) (t : ℝ) (v : X) :=
  t^(-s) * lever s v * J.val (y+t • v) t

def Test.slantD (J : Test n) (s : ℝ) (y : X) (t : ℝ) (v : X) :=
  t^(-s) * lever s v *
    (⟪J.dx (y+t • v) t,v⟫ + J.dt (y+t • v) t - s/t * J.val (y+t • v) t)

theorem Test.plumb_diff (J : Test n) (s : ℝ) (y x : X) (ht : 0 < t) :
    HasDerivAt (fun z => J.plumb s y z x) (J.plumbD s y t x) t := by
  convert (bulk_d s ht (x-y)).mul (J.vertical ht x) using 1
  · rfl
  unfold plumbD
  ring

theorem Test.slant_diff (J : Test n) (s : ℝ) (y v : X) (ht : 0 < t) :
    HasDerivAt (fun z => J.slant s y z v) (J.slantD s y t v) t := by
  have h := Real.hasDerivAt_rpow_const (p:=-s) (Or.inl ht.ne')
  convert (h.mul_const (lever s v)).mul (J.line y v t ht) using 1
  · rfl
  unfold slantD
  rw [Real.rpow_sub_one ht.ne']
  ring

#print axioms Test.plumb_diff
#print axioms Test.slant_diff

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

variable {J : Test n}

theorem ip_meas {α : Type*} [MeasurableSpace α] {f g : α → X}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun z => ⟪f z,g z⟫) :=
  (continuous_fst.inner (𝕜:=ℝ) continuous_snd).measurable.comp (hf.prodMk hg)

theorem Test.split_meas (J : Test n) (s : ℝ) (y : X) (ht : 0 < t) :
    Measurable (J.plumb s y t) ∧ Measurable (J.plumbD s y t) ∧
    Measurable (J.slant s y t) ∧ Measurable (J.slantD s y t) := by
  obtain ⟨h,hx,hz⟩ := J.meas t ht
  have hm : Measurable (fun x : X => bulk s t (x-y)) := by
    unfold bulk
    fun_prop
  have hl : Measurable (fun x : X => t^(-s) * lever s x) := by
    unfold lever liftWeight
    fun_prop
  have hi : Measurable (fun v : X => y+t • v) := by fun_prop
  refine ⟨hm.mul h,hm.mul (hz.sub (Measurable.mul ?_ h)),hl.mul (h.comp hi),?_⟩
  · fun_prop
  exact hl.mul (((ip_meas (hx.comp hi) measurable_id).add (hz.comp hi)).sub
    (measurable_const.mul (h.comp hi)))

theorem lever_le (v : X) (s : ℝ) : lever s v ≤ liftWeight s v :=
  div_le_self (liftWeight_pos s v).le (by nlinarith)

theorem lever_lin (v : X) (s : ℝ) : lever s v * ‖v‖ ≤ liftWeight s v := by
  rw [lever,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖-1)]) (liftWeight_pos s v).le

#print axioms ip_meas
#print axioms Test.split_meas
#print axioms lever_le
#print axioms lever_lin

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

variable {J : Test n}

def Test.atHeight (J : Test n) (t M : ℝ) :=
  ∀ x, |J.val x t| ≤ M ∧ ‖J.dx x t‖ ≤ M ∧ |J.dt x t| ≤ M

theorem Test.plumb_le (s : ℝ) (ht : 0 < t) (h : J.atHeight t M)
    (y x : X) : ‖J.plumb s y t x‖ ≤ M * bulk s t (x-y) := by
  rw [plumb,Real.norm_eq_abs,abs_mul,abs_of_pos (bulk_pos s ht _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h x).1 (bulk_pos s ht _).le

theorem Test.plumbD_le (hs : 0 < s) (ha : 0 < a) (hu : a ≤ t)
    (h : J.atHeight t M) (y x : X) :
    ‖J.plumbD s y t x‖ ≤ (M+((n:ℝ)+s)/a*M) * bulk s a (x-y) := by
  have ht := ha.trans_le hu
  have hm : 0 ≤ M := (abs_nonneg _).trans (h x).1
  have hz : ((n:ℝ)+s)*t/(t^2+‖x-y‖^2) ≤ ((n:ℝ)+s)/a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    have h₀ : t*a ≤ t^2+‖x-y‖^2 := by nlinarith [sq_nonneg ‖x-y‖]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  rw [plumbD,Real.norm_eq_abs,abs_mul,abs_of_pos (bulk_pos s ht _),mul_comm]
  refine mul_le_mul ?_ (bulk_mono hs ha hu _) (bulk_pos s ht _).le (by positivity)
  refine (abs_sub _ _).trans (add_le_add (h x).2.2 ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ ((n:ℝ)+s)*t/(t^2+‖x-y‖^2) by positivity)]
  exact mul_le_mul hz (h x).1 (abs_nonneg _) (by positivity)

#print axioms Test.plumb_le
#print axioms Test.plumbD_le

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

variable {J : Test n}

theorem Test.slant_le (s : ℝ) (ht : 0 < t) (h : J.atHeight t M)
    (y v : X) : ‖J.slant s y t v‖ ≤ (t^(-s)*M) * liftWeight s v := by
  rw [slant,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos (by positivity) (lever_pos _ _)),
    mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h _).1 (by positivity)) (lever_le _ _)
    (lever_pos _ _).le (mul_nonneg (by positivity) ((abs_nonneg _).trans (h v).1))

theorem Test.slantD_le (hs : 0 < s) (ha : 0 < a) (hu : a ≤ t)
    (h : J.atHeight t M) (y v : X) :
    ‖J.slantD s y t v‖ ≤ (a^(-s)*(M+M+s/a*M)) * liftWeight s v := by
  have ht := ha.trans_le hu
  have hm : 0 ≤ M := (abs_nonneg _).trans (h y).1
  let x := y+t • v
  have h₁ : |⟪J.dx x t,v⟫ + J.dt x t - s/t * J.val x t| ≤
      M*‖v‖+M+s/a*M := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h x).2.1 (norm_nonneg _))) (h x).2.2)) ?_)
    rw [abs_mul,abs_of_pos (div_pos hs ht)]
    exact mul_le_mul (div_le_div_of_nonneg_left hs.le ha hu) (h x).1 (abs_nonneg _) (by positivity)
  rw [slantD,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos (by positivity) (lever_pos _ _)),
    mul_assoc (t^(-s)),mul_assoc (a^(-s))]
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hu (neg_nonpos.mpr hs.le)) _
    (mul_nonneg (lever_pos _ _).le (abs_nonneg _)) (by positivity)
  apply (mul_le_mul_of_nonneg_left h₁ (lever_pos v s).le).trans
  have h₂ := mul_le_mul_of_nonneg_left (lever_lin v s) hm
  have h₃ := mul_le_mul_of_nonneg_left (lever_le v s) (show 0 ≤ M+s/a*M by positivity)
  linarith only [h₂,h₃]

#print axioms Test.slant_le
#print axioms Test.slantD_le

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

variable {J : Test n}

theorem Test.plumb_int [NeZero n] (J : Test n) (hs : 0 < s) (y : X) (ht : 0 < t) :
    Integrable (J.plumb s y t) vol := by
  obtain ⟨M,_,h⟩ := J.fixed ht
  exact ((bulk_int hs ht y).const_mul M).mono'
    (J.split_meas s y ht).1.aestronglyMeasurable (ae_of_all _ (plumb_le s ht h y))

theorem Test.slant_int [NeZero n] (J : Test n) (hs : 0 < s) (y : X) (ht : 0 < t) :
    Integrable (J.slant s y t) vol := by
  obtain ⟨M,_,h⟩ := J.fixed ht
  exact ((liftWeight_int hs).const_mul (t^(-s)*M)).mono'
    (J.split_meas s y ht).2.2.1.aestronglyMeasurable (ae_of_all _ (slant_le s ht h y))

theorem Test.plumb_d [NeZero n] (J : Test n) (hs : 0 < s) (y : X) (ht : 0 < t) :
    Integrable (J.plumbD s y t) vol ∧
    HasDerivAt (fun a => ∫ x, J.plumb s y a x) (∫ x, J.plumbD s y t x) t := by
  have ha := half_pos ht
  have hj : Icc (t/2) (2*t) ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  obtain ⟨M,_,h⟩ := J.slab _ ha _ (show 0 < 2*t by positivity)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=J.plumb s y) (F':=J.plumbD s y)
    hj ((lt_mem_nhds ht).mono fun a h' => (J.split_meas s y h').1.aestronglyMeasurable)
    (J.plumb_int hs y ht) (J.split_meas s y ht).2.1.aestronglyMeasurable
    (ae_of_all _ fun x z hz => plumbD_le hs ha hz.1 (fun u => h u z hz) y x)
    ((bulk_int hs ha y).const_mul _) (ae_of_all _ fun x z hz =>
      J.plumb_diff s y x (ha.trans_le hz.1))

theorem Test.slant_d [NeZero n] (J : Test n) (hs : 0 < s) (y : X) (ht : 0 < t) :
    Integrable (J.slantD s y t) vol ∧
    HasDerivAt (fun a => ∫ v, J.slant s y a v) (∫ v, J.slantD s y t v) t := by
  have ha := half_pos ht
  have hj : Icc (t/2) (2*t) ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  obtain ⟨M,_,h⟩ := J.slab _ ha _ (show 0 < 2*t by positivity)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=J.slant s y) (F':=J.slantD s y)
    hj ((lt_mem_nhds ht).mono fun a h' => (J.split_meas s y h').2.2.1.aestronglyMeasurable)
    (J.slant_int hs y ht) (J.split_meas s y ht).2.2.2.aestronglyMeasurable
    (ae_of_all _ fun v z hz => slantD_le hs ha hz.1 (fun u => h u z hz) y v)
    ((liftWeight_int hs).const_mul _) (ae_of_all _ fun v z hz =>
      J.slant_diff s y v (ha.trans_le hz.1))

#print axioms Test.plumb_int
#print axioms Test.slant_int
#print axioms Test.plumb_d
#print axioms Test.slant_d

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

variable {J : Test n}

def Test.flow (J : Test n) (s : ℝ) (y : X) (t : ℝ) (x : X) :=
  t^(1-s) * verticalK s x t y * J.val x t

def Test.work (J : Test n) (s : ℝ) (y : X) (t : ℝ) (x : X) :=
  t^(1-s) * (⟪J.dx x t,horizontalK s x t y⟫ + J.dt x t * verticalK s x t y)

theorem Test.flux_meas (J : Test n) (s : ℝ) (ht : 0 < t) :
    Measurable (fun p : X × X => J.flow s p.1 t p.2) ∧
    Measurable (fun p : X × X => J.work s p.1 t p.2) := by
  obtain ⟨h,hx,hz⟩ := J.meas t ht
  have hv : Measurable (fun p : X × X => verticalK s p.2 t p.1) := by
    unfold verticalK poissonAt rayFactor
    simp only [inner_zero_right]
    fun_prop
  have hh : Measurable (fun p : X × X => horizontalK s p.2 t p.1) := by
    unfold horizontalK poissonAt
    fun_prop
  exact ⟨(measurable_const.mul hv).mul (h.comp measurable_snd),measurable_const.mul
    ((ip_meas (hx.comp measurable_snd) hh).add ((hz.comp measurable_snd).mul hv))⟩

theorem bulk_symm (s t : ℝ) (x y : X) : bulk s t (y-x) = bulk s t (x-y) := by
  simp only [bulk,norm_sub_rev y x]

theorem gradient_bulk (hs : 0 < s) (ht : 0 < t) (x y : X) :
    t^(1-s)*‖horizontalK s x t y‖ ≤ costK n s * bulk s t (x-y) ∧
    t^(1-s)*|verticalK s x t y| ≤ costK n s * bulk s t (x-y) := by
  have h : t^(1-s) * (costK n s/t * poissonAt s t (y-x)) =
      costK n s * bulk s t (x-y) := by
    rw [poisson_bulk,bulk_symm s t x y,Real.rpow_sub ht,Real.rpow_one]
    field_simp
  exact ⟨(mul_le_mul_of_nonneg_left (gradient_bounds hs ht x y).1
    (by positivity)).trans_eq h,(mul_le_mul_of_nonneg_left (gradient_bounds hs ht x y).2
    (by positivity)).trans_eq h⟩

#print axioms Test.flux_meas
#print axioms bulk_symm
#print axioms gradient_bulk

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

variable {J : Test n}

theorem Test.flow_bounds (hs : 0 < s) (ha : 0 < a) (hu : a ≤ t)
    (h : J.atHeight t M) (y x : X) :
    ‖J.flow s y t x‖ ≤ (M*costK n s)*bulk s a (x-y) ∧
    ‖J.work s y t x‖ ≤ (2*M*costK n s)*bulk s a (x-y) := by
  have ht := ha.trans_le hu
  have hm := (abs_nonneg _).trans (h x).1
  have hk : 0 ≤ costK n s := by unfold costK; positivity
  obtain ⟨h₁,h₂⟩ := gradient_bulk hs ht x y
  have h₃ := mul_le_mul_of_nonneg_left (bulk_mono hs ha hu (x-y)) hk
  have h₄ := mul_le_mul (h x).2.1 (h₁.trans h₃) (by positivity) hm
  have h₅ := mul_le_mul (h x).2.2 (h₂.trans h₃) (by positivity) hm
  constructor
  · rw [flow,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (show 0 < t^(1-s) by positivity),
      mul_comm _ |J.val x t|,mul_assoc M]
    exact mul_le_mul (h x).1 (h₂.trans h₃) (by positivity) hm
  rw [work,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < t^(1-s) by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    (abs_real_inner_le_norm _ _) (le_of_eq (abs_mul _ _)))) (by positivity)).trans ?_
  linarith only [h₄,h₅]

theorem Test.flow_int [NeZero n] (J : Test n) (hs : 0 < s) (y : X) (ht : 0 < t) :
    Integrable (J.flow s y t) vol ∧ Integrable (J.work s y t) vol := by
  obtain ⟨M,_,h⟩ := J.fixed ht
  have h₁ := bulk_int hs ht y
  have hm := J.flux_meas s ht
  have i : Measurable (fun x : X => (y,x)) := measurable_const.prodMk measurable_id
  exact ⟨(h₁.const_mul (M*costK n s)).mono' (hm.1.comp i).aestronglyMeasurable
    (ae_of_all _ fun x => (flow_bounds hs ht le_rfl h y x).1),
    (h₁.const_mul (2*M*costK n s)).mono' (hm.2.comp i).aestronglyMeasurable
    (ae_of_all _ fun x => (flow_bounds hs ht le_rfl h y x).2)⟩

#print axioms Test.flow_bounds
#print axioms Test.flow_int

end NonLocalLib.Application.F5.Reduction
