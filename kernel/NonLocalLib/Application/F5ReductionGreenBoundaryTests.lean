module

public import NonLocalLib.Application.F5ReductionGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, truncation at the base of a layer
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

/-- A measurable competitor of locally finite energy, in one bounded
comparison region. The sign of its perimeter difference is not assumed. -/
structure PairIn (s : ℝ) (B E F : Set X) : Prop where
  region : MeasurableSet B
  bounded : Bornology.IsBounded B
  start : MeasurableSet E
  finish : MeasurableSet F
  agree : ∀ x ∉ B, x ∈ F ↔ x ∈ E
  finE : perimeter s B E ≠ ∞
  finF : perimeter s B F ≠ ∞

def bit (E : Set X) (x : X) : ℝ := if x ∈ E then 1 else 0
def stepBit (E : Set X) (p : X × X) : ℝ := bit E p.2 - bit E p.1

def touched (B : Set X) (p : X × X) := p.1 ∈ B ∨ p.2 ∈ B

def kinetic (s : ℝ) (p : X × X) := ‖p.1-p.2‖^(-(n:ℝ)-s)
def directed (s : ℝ) (B E : Set X) (p : X × X) := (pairs s B E p).toReal
def crossed (s : ℝ) (B E : Set X) (p : X × X) :=
  directed s B E p + directed s B E p.swap

theorem bit_meas (he : MeasurableSet E) : Measurable (bit E) :=
  Measurable.ite he measurable_const measurable_const

theorem step_meas (he : MeasurableSet E) : Measurable (stepBit E) :=
  ((bit_meas he).comp measurable_snd).sub ((bit_meas he).comp measurable_fst)

theorem PairIn.delta (h : PairIn s B E F) (x : X) :
    bit (F ∩ B) x - bit (E ∩ B) x = bit F x - bit E x := by
  by_cases hx : x ∈ B
  · simp [bit,hx]
  simp [bit,hx,h.agree x hx]

theorem PairIn.steps (h : PairIn s B E F) (p : X × X) :
    stepBit (F ∩ B) p - stepBit (E ∩ B) p = stepBit F p - stepBit E p := by
  unfold stepBit
  linarith only [h.delta p.1,h.delta p.2]

#print axioms bit_meas
#print axioms step_meas
#print axioms PairIn.delta
#print axioms PairIn.steps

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

theorem direct_total (hb : MeasurableSet B) (he : MeasurableSet E) (hf : perimeter s B E ≠ ∞) :
    Integrable (directed s B E) pvol ∧
      (∫ p, directed s B E p ∂pvol) = (perimeter s B E).toReal := by
  have m := pairMeasurable s hb he
  have fin : ∀ p, pairs s B E p < ∞ := by
    intro p
    unfold pairs indicator
    split
    · exact ENNReal.ofReal_lt_top
    exact ENNReal.zero_lt_top
  refine ⟨⟨m.ennreal_toReal.aestronglyMeasurable,?_⟩,
    integral_toReal m.aemeasurable (ae_of_all _ fin)⟩
  apply (hasFiniteIntegral_iff_ofReal (f:=directed s B E)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).mpr
  simp only [directed,ENNReal.ofReal_toReal (fin _).ne]
  exact lt_top_iff_ne_top.mpr hf

theorem cross_total (hb : MeasurableSet B) (he : MeasurableSet E) (hf : perimeter s B E ≠ ∞) :
    Integrable (crossed s B E) pvol ∧
      (∫ p, crossed s B E p ∂pvol) = 2*(perimeter s B E).toReal := by
  obtain ⟨hi,h⟩ := direct_total hb he hf
  refine ⟨hi.add hi.swap,?_⟩
  unfold crossed
  have hi' : Integrable (fun p => directed s B E p.swap) pvol := hi.swap
  rw [integral_add hi hi',integral_prod_swap,h,two_mul]

theorem cross_formula (s : ℝ) (B E : Set X) (p : X × X) :
    crossed s B E p = if touched B p then kinetic s p * |stepBit E p| else 0 := by
  have hp : 0 ≤ ‖p.1-p.2‖^(-(n:ℝ)-s) := by positivity
  have he : p.2 ∈ B ∨ p.1 ∈ B ↔ touched B p := or_comm
  have hf : p.1 ∈ B ∨ p.2 ∈ B ↔ touched B p := Iff.rfl
  by_cases h : touched B p <;> by_cases h₁ : p.1 ∈ E <;> by_cases h₂ : p.2 ∈ E <;>
    simp [crossed,directed,pairs,kinetic,stepBit,bit,he,hf,h,h₁,h₂,
      norm_sub_rev p.2 p.1,ENNReal.toReal_ofReal hp]

theorem cross_sq (E : Set X) (p : X × X) : |stepBit E p| = stepBit E p ^ 2 := by
  by_cases h₁ : p.1 ∈ E <;> by_cases h₂ : p.2 ∈ E <;> simp [stepBit,bit,h₁,h₂]

#print axioms direct_total
#print axioms cross_total
#print axioms cross_formula
#print axioms cross_sq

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

/-- Both differences are bounded extensions of the same change of trace.
The first vanishes outside the comparison cylinder. -/
structure Traces (s : ℝ) (B E F : Set X) (J H : Test n) : Prop where
  localJ : J.localIn B
  both : ∃ M > (0:ℝ), ∀ x t, 0 < t → |J.val x t| ≤ M ∧ |H.val x t| ≤ M
  boundary : ∀ᵐ x ∂vol,
    Tendsto (J.val x) (𝓝[>] 0) (𝓝 (liftMass n s * (bit F x-bit E x))) ∧
    Tendsto (H.val x) (𝓝[>] 0) (𝓝 (liftMass n s * (bit F x-bit E x)))

def testsAt (E F : Set X) (J H : Test n) (t : ℝ) (p : X × X) :=
  2 * stepBit F p * J.val p.1 t - (stepBit F p-stepBit E p) * H.val p.1 t

def traceAt (s : ℝ) (E F : Set X) (p : X × X) :=
  s * kinetic s p * ((stepBit F p+stepBit E p) * (liftMass n s * (bit F p.1-bit E p.1)))

theorem tests_meas (he : MeasurableSet E) (hf : MeasurableSet F)
    (J H : Test n) (ht : 0 < t) : Measurable (testsAt E F J H t) :=
  ((measurable_const.mul (step_meas hf)).mul ((J.meas t ht).1.comp measurable_fst)).sub
    (((step_meas hf).sub (step_meas he)).mul ((H.meas t ht).1.comp measurable_fst))

theorem tests_le (E F : Set X) {p : X × X} (hj : |J.val p.1 t| ≤ M)
    (hh : |H.val p.1 t| ≤ M) :
    |testsAt E F J H t p| ≤ 3*M*(|stepBit E p| + |stepBit F p|) := by
  have hm := (abs_nonneg _).trans hj
  unfold testsAt
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*|stepBit F p| by positivity)
  have h₂ := mul_le_mul (abs_sub (stepBit F p) (stepBit E p)) hh (abs_nonneg _)
    (by positivity)
  linarith only [h₁,h₂,mul_nonneg hm (abs_nonneg (stepBit E p))]

theorem PairIn.untouched (h : PairIn s B E F) (hc : J.localIn B)
    (H : Test n) (ht : 0 < t) {p : X × X} (hp : ¬ touched B p) :
    testsAt E F J H t p = 0 := by
  obtain ⟨hx,hy⟩ := not_or.mp hp
  simp [testsAt,stepBit,bit,h.agree p.1 hx,h.agree p.2 hy,(hc p.1 hx t ht).1]

#print axioms tests_meas
#print axioms tests_le
#print axioms PairIn.untouched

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

def surface (s t : ℝ) (p : X × X) := t^(1-s) * verticalK s p.1 t p.2

theorem surface_meas (n : ℕ) (s t : ℝ) : Measurable (surface (n:=n) s t) := by
  unfold surface verticalK poissonAt rayFactor
  simp only [inner_zero_right]
  fun_prop

theorem surface_bound (hs : 0 < s) (ht : 0 < t) (p : X × X) :
    |surface s t p| ≤ costK n s * bulk s t (p.1-p.2) := by
  rw [surface,abs_mul,abs_of_pos (show 0 < t^(1-s) by positivity)]
  exact (gradient_bulk hs ht _ _).2

theorem surface_le (hs : 0 < s) (ht : 0 < t) {p : X × X} (hp : p.1 ≠ p.2) :
    |surface s t p| ≤ costK n s * kinetic s p := by
  have h : 0 < ‖p.1-p.2‖ := norm_sub_pos_iff.mpr hp
  apply (surface_bound hs ht p).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold costK; positivity)
  have he : kinetic s p = (‖p.1-p.2‖^2)^((-(n:ℝ)-s)/2) := by
    rw [kinetic,← Real.rpow_natCast _ 2,← Real.rpow_mul h.le]
    push_cast
    ring_nf
  rw [he,bulk]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem surface_zero (s : ℝ) {p : X × X} (hp : p.1 ≠ p.2) :
    Tendsto (fun t => surface s t p) (𝓝[>] 0) (𝓝 (s * kinetic s p)) := by
  have h : 0 < ‖p.1-p.2‖ := norm_sub_pos_iff.mpr hp
  let G (t : ℝ) := s * bulk s t (p.1-p.2) - ((n:ℝ)+s) * tilt s t (p.1-p.2)
  have c : ContinuousAt G 0 := by
    have hq : ContinuousAt (fun t : ℝ => t^2+‖p.1-p.2‖^2) 0 := by fun_prop
    have he : (0:ℝ)^2 + ‖p.1-p.2‖^2 ≠ 0 := by positivity
    have hb : ContinuousAt (fun t => bulk s t (p.1-p.2)) 0 :=
      hq.rpow_const (Or.inl he)
    have ha : ContinuousAt (fun t : ℝ => t^2) 0 := by fun_prop
    exact (continuousAt_const.mul hb).sub
      (continuousAt_const.mul ((ha.div hq he).mul hb))
  have g : G 0 = s * kinetic s p := by
    simp only [G,tilt,bulk,kinetic,zero_pow (two_ne_zero),zero_div,zero_mul,mul_zero,
      sub_zero,zero_add]
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul h.le]
    push_cast
    ring_nf
  rw [← g]
  refine c.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (weight_vertical s (show 0 < t from ht) p.1 p.2).symm

theorem surface_top (hs : 0 < s) (p : X × X) :
    Tendsto (fun t => surface s t p) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => t^2+‖p.1-p.2‖^2) atTop atTop :=
    tendsto_atTop_mono (f:=fun t : ℝ => t^2)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (tendsto_pow_atTop (by decide))
  have hq : 0 < ((n:ℝ)+s)/2 := by positivity
  have h : Tendsto (fun t => bulk s t (p.1-p.2)) atTop (𝓝 0) := by
    unfold bulk
    rw [show (-(n:ℝ)-s)/2 = -(((n:ℝ)+s)/2) by ring]
    exact (tendsto_rpow_neg_atTop hq).comp hu
  apply squeeze_zero_norm' (a:=fun t => costK n s * bulk s t (p.1-p.2))
  · exact (eventually_gt_atTop 0).mono fun t ht => surface_bound hs ht p
  simpa using h.const_mul (costK n s)

#print axioms surface_meas
#print axioms surface_bound
#print axioms surface_le
#print axioms surface_zero
#print axioms surface_top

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

def bill (s : ℝ) (E F : Set X) (J H : Test n) (t : ℝ) (p : X × X) :=
  surface s t p * testsAt E F J H t p

def allowance (s : ℝ) (B E F : Set X) (M : ℝ) (p : X × X) :=
  (costK n s * (3*M)) * (crossed s B E p + crossed s B F p)

theorem PairIn.allow_int (h : PairIn s B E F) (M : ℝ) :
    Integrable (allowance s B E F M) pvol :=
  (((cross_total h.region h.start h.finE).1).add
    (cross_total h.region h.finish h.finF).1).const_mul _

theorem PairIn.bill_meas (h : PairIn s B E F) (J H : Test n) (ht : 0 < t) :
    Measurable (bill s E F J H t) :=
  (surface_meas n s t).mul (tests_meas h.start h.finish J H ht)

theorem PairIn.bill_le (h : PairIn s B E F) (hs : 0 < s) (hc : J.localIn B)
    (ht : 0 < t) (p : X × X) (hv : |J.val p.1 t| ≤ M ∧ |H.val p.1 t| ≤ M) :
    ‖bill s E F J H t p‖ ≤ allowance s B E F M p := by
  rw [allowance,cross_formula,cross_formula,bill,Real.norm_eq_abs,abs_mul]
  by_cases hp : touched B p
  · rw [ite_eq_left hp,ite_eq_left hp]
    by_cases hn : p.1 = p.2
    · simp [testsAt,stepBit,hn]
    have hl := mul_le_mul (surface_le hs ht hn) (tests_le E F hv.1 hv.2)
      (abs_nonneg _) (by unfold costK kinetic; positivity)
    exact hl.trans (by ring_nf; exact le_rfl)
  rw [ite_eq_right hp,ite_eq_right hp,h.untouched hc H ht hp]
  simp

theorem Traces.bill_int (hts : Traces s B E F J H) (h : PairIn s B E F)
    (hs : 0 < s) (ht : 0 < t) : Integrable (bill s E F J H t) pvol := by
  obtain ⟨M,_,hv⟩ := hts.both
  exact (h.allow_int M).mono' (h.bill_meas J H ht).aestronglyMeasurable
    (ae_of_all _ fun p => h.bill_le hs hts.localJ ht p (hv p.1 t ht))

#print axioms PairIn.allow_int
#print axioms PairIn.bill_meas
#print axioms PairIn.bill_le
#print axioms Traces.bill_int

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

theorem Traces.bill_zero (h : Traces s B E F J H) :
    ∀ᵐ p ∂pvol, Tendsto (fun t => bill s E F J H t p) (𝓝[>] 0)
      (𝓝 (traceAt s E F p)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.boundary] with p hp
  by_cases hn : p.1 = p.2
  · simp [bill,testsAt,stepBit,traceAt,hn]
  have h₁ := hp.1.const_mul (2 * stepBit F p)
  have h₂ := hp.2.const_mul (stepBit F p-stepBit E p)
  have ha := (surface_zero s hn).mul (h₁.sub h₂)
  unfold traceAt
  convert ha using 2
  · rfl
  ring

theorem Traces.bill_top (h : Traces s B E F J H) (hs : 0 < s) (p : X × X) :
    Tendsto (fun t => bill s E F J H t p) atTop (𝓝 0) := by
  obtain ⟨M,_,hv⟩ := h.both
  let z := 3*M*(|stepBit E p|+|stepBit F p|)
  apply squeeze_zero_norm' (a:=fun t => |surface s t p| * z)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [bill,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (tests_le E F (hv p.1 t ht).1 (hv p.1 t ht).2) (abs_nonneg _)
  simpa using (surface_top hs p).abs.mul_const z

theorem Traces.tend_top (h : Traces s B E F J H) (hp : PairIn s B E F) (hs : 0 < s) :
    Tendsto (fun t => ∫ p, bill s E F J H t p ∂pvol) atTop (𝓝 0) := by
  obtain ⟨M,_,hv⟩ := h.both
  have ha := tendsto_integral_filter_of_dominated_convergence
    (F:=bill s E F J H) (f:=fun _ => (0:ℝ)) (allowance s B E F M)
    ((eventually_gt_atTop 0).mono fun _ ht => (hp.bill_meas J H ht).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun t ht =>
      ae_of_all _ fun p => hp.bill_le hs h.localJ ht p (hv p.1 t ht))
    (hp.allow_int M) (ae_of_all _ (h.bill_top hs))
  simpa using ha

#print axioms Traces.bill_zero
#print axioms Traces.bill_top
#print axioms Traces.tend_top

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

theorem PairIn.balance (h : PairIn s B E F) (p : X × X) :
    traceAt s E F p + traceAt s E F p.swap =
      s * liftMass n s * (crossed s B E p - crossed s B F p) := by
  have hm : kinetic s p.swap = kinetic s p := by
    simp only [kinetic,Prod.fst_swap,Prod.snd_swap,norm_sub_rev p.2 p.1]
  rw [traceAt,traceAt,hm,cross_formula,cross_formula,cross_sq,cross_sq]
  by_cases ht : touched B p
  · rw [ite_eq_left ht,ite_eq_left ht]
    simp only [stepBit,Prod.fst_swap,Prod.snd_swap]
    ring
  obtain ⟨hx,hy⟩ := not_or.mp ht
  simp [touched,hx,hy,bit,h.agree p.1 hx,h.agree p.2 hy]

theorem PairIn.trace_meas (h : PairIn s B E F) : Measurable (traceAt s E F) := by
  have hm : Measurable (kinetic (n:=n) s) := by
    unfold kinetic
    fun_prop
  exact (measurable_const.mul hm).mul (((step_meas h.finish).add (step_meas h.start)).mul
    (measurable_const.mul (((bit_meas h.finish).comp measurable_fst).sub
      ((bit_meas h.start).comp measurable_fst))))

theorem PairIn.balance_total (h : PairIn s B E F) (hi : Integrable (traceAt s E F) pvol) :
    (∫ p, traceAt s E F p ∂pvol) =
      s * liftMass n s * ((perimeter s B E).toReal - (perimeter s B F).toReal) := by
  have hE := cross_total h.region h.start h.finE
  have hF := cross_total h.region h.finish h.finF
  have hi' : Integrable (fun p => traceAt s E F p.swap) pvol := hi.swap
  have hu := integral_congr_ae (ae_of_all pvol (fun p => h.balance p))
  rw [integral_add hi hi',integral_prod_swap,integral_const_mul,integral_sub hE.1 hF.1,
    hE.2,hF.2] at hu
  linarith only [hu]

#print axioms PairIn.balance
#print axioms PairIn.trace_meas
#print axioms PairIn.balance_total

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

theorem Traces.trace_int (h : Traces s B E F J H) (hp : PairIn s B E F) (hs : 0 < s) :
    Integrable (traceAt s E F) pvol := by
  obtain ⟨M,_,hv⟩ := h.both
  refine (hp.allow_int M).mono' hp.trace_meas.aestronglyMeasurable ?_
  filter_upwards [h.bill_zero] with p hl
  apply le_of_tendsto hl.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hp.bill_le hs h.localJ ht p (hv p.1 t ht)

/-- A signed identity. The same constant occurs for both competitors.
In particular a minimizing trace makes this boundary value nonpositive. -/
theorem Traces.tend_zero (h : Traces s B E F J H) (hp : PairIn s B E F) (hs : 0 < s) :
    Tendsto (fun t => ∫ p, bill s E F J H t p ∂pvol) (𝓝[>] 0)
      (𝓝 (s * liftMass n s * ((perimeter s B E).toReal - (perimeter s B F).toReal))) := by
  obtain ⟨M,_,hv⟩ := h.both
  rw [← hp.balance_total (h.trace_int hp hs)]
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact tendsto_integral_filter_of_dominated_convergence
    (F:=bill s E F J H) (f:=traceAt s E F) (allowance s B E F M)
    (ha.mono fun _ ht => (hp.bill_meas J H ht).aestronglyMeasurable)
    (ha.mono fun t ht => ae_of_all _ fun p => hp.bill_le hs h.localJ ht p (hv p.1 t ht))
    (hp.allow_int M) h.bill_zero

theorem PairIn.sign [NeZero n] (hp : PairIn s B E F) (hs : 0 < s) (hm : minimizes s E) :
    s * liftMass n s * ((perimeter s B E).toReal - (perimeter s B F).toReal) ≤ 0 := by
  have h := hm B hp.region hp.bounded F hp.finish hp.agree
  have hu : 0 < liftMass n s := liftWeight_mass hs
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hs hu).le
    (sub_nonpos.mpr (ENNReal.toReal_mono hp.finF h))

#print axioms Traces.trace_int
#print axioms Traces.tend_zero
#print axioms PairIn.sign

end NonLocalLib.Application.F5.Reduction
