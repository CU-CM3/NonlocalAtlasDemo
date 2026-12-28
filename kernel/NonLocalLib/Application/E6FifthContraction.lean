module

public import NonLocalLib.Application.E6FifthPressureBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The intrinsic oscillation iteration

Choose a spatial ratio ρ such that both ρ and ρ^σ are at most 1/8.
This also covers orders below one, when shrinking the radius by a fixed
factor of eight would not give a short enough time window.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E5Parabolic E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
variable [FractionalOrder E]
local notation "sF" => orderAt E
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E (orderAt E)
local notation "bond" => jumps μ (orderAt E) c
variable {G P T : Energy (jumps μ (orderAt E) c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

/-! ## A universal spatial reduction and bounds for the next time length -/

section
/-- A parabolic cylinder has spatial scale `R` and time scale `R^σ`.
Contract both scales by at least a factor of eight, including when `σ < 1`. -/
def shrinkFactor (E : Type*) [FractionalOrder E] :=
  min (1/8:ℝ) ((1/8:ℝ)^((orderAt E)⁻¹))

theorem shrinkFactor_pos (E : Type*) [FractionalOrder E] : 0 < shrinkFactor E := by
  unfold shrinkFactor
  positivity

theorem shrinkFactor_le (E : Type*) [FractionalOrder E] : shrinkFactor E ≤ 1/8 :=
  min_le_left _ _

theorem timeFactor_le (E : Type*) [FractionalOrder E] :
    shrinkFactor E ^ (orderAt E) ≤ 1/8 := by
  apply (Real.rpow_le_rpow (shrinkFactor_pos E).le (min_le_right _ _) (order_mem E).1.le).trans_eq
  exact Real.rpow_inv_rpow (by norm_num) (order_mem E).1.ne'

def fraction (E : Type*) [FractionalOrder E] (p : ℝ) :=
  (1/2:ℝ)^p * min (shrinkFactor E) (shrinkFactor E ^ (orderAt E))

theorem fraction_pos (E : Type*) [FractionalOrder E] (p : ℝ) : 0 < fraction E p := by
  have := shrinkFactor_pos E
  unfold fraction
  positivity

theorem fraction_shrink (E : Type*) [FractionalOrder E] (hp : 0 < p) :
    fraction E p ≤ shrinkFactor E := by
  have := shrinkFactor_pos E
  exact (mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one (by norm_num) (by norm_num) hp.le)).trans (min_le_left _ _)

theorem fraction_le (E : Type*) [FractionalOrder E] (hp : 0 < p) : fraction E p ≤ 1/8 :=
  (fraction_shrink E hp).trans (shrinkFactor_le E)

theorem scale_limits (hp : 0 < p) (ha : a ∈ Icc (1/2:ℝ) 1) :
    a^(p-1) ∈ Icc ((1/2:ℝ)^p) 2 := by
  have ha' := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ha.1
  rw [Real.rpow_sub_one ha'.ne']
  constructor
  · exact (Real.rpow_le_rpow (by norm_num) ha.1 hp.le).trans
      (le_div_self (by positivity) ha' ha.2)
  rw [div_le_iff₀ ha']
  exact (Real.rpow_le_one ha'.le ha.2 hp.le).trans (by linarith [ha.1])

theorem span_shrink (E : Type*) [FractionalOrder E] (hp : 0 < p) (hk : 0 < κ) (hr : 0 < R)
    (hb : 0 < b) (hb' : b' ∈ Icc (b/2) b) :
    span E p b' κ (R*shrinkFactor E) ∈ Icc (fraction E p * span E p b κ R) (span E p b κ R / 4) := by
  have hs := scale_limits hp (show b'/b ∈ Icc (1/2:ℝ) 1 from
    ⟨(le_div_iff₀ hb).mpr (by linarith [hb'.1]), div_le_one_of_le₀ hb'.2 hb.le⟩)
  have hF := shrinkFactor_pos E
  have he : span E p b' κ (R*shrinkFactor E) =
      ((b'/b)^(p-1)*shrinkFactor E^(orderAt E)) * span E p b κ R := by
    unfold span
    rw [Real.div_rpow (by linarith [hb'.1] : 0 ≤ b') hb.le,Real.mul_rpow hr.le hF.le]
    field_simp
  have hT := span_pos E p hb hk hr
  rw [he]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hs.1 (min_le_right _ _) (by positivity)
      ((by positivity : 0 ≤ (1/2:ℝ)^p).trans hs.1)) hT.le
  have h := mul_le_mul hs.2 (timeFactor_le E) (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h hT.le]

structure Reduction (μ : Measure E) (q ε δ : ℝ) : Prop where
  pos : 0 < δ
  cap : δ ≤ 1/4
  reach : δ ≤ (ε/2)^q
  tails : δ*tailC μ ≤ ε/4

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem reduction (μ : Measure E) (q : ℝ) (hε : 0 < ε) :
    ∃ δ, Reduction μ q ε δ := by
  let D := 1 + |tailC μ|
  have hD : 0 < D := by unfold D; positivity
  let δ := min (min (1/4) ((ε/2)^q)) (ε/4/D)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one)) hδ.le).trans
      ((le_div_iff₀ hD).mp (min_le_right _ _))

end

/-! ## Shifting one endpoint of a pressure band -/

section
variable (hd : Reduction μ q ε δ)

def ceiling (b A δ j : ℝ) := if j = 1 then b else b-δ*A

theorem Side.bounds (hs : Side b A e j) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hA : 0 < A) (hb : A ≤ b) :
    ceiling b A δ j ∈ Icc (b/2) b ∧ (1-δ)*A ≤ ceiling b A δ j := by
  have h₁ := mul_pos hd hA
  have h₂ := mul_le_mul_of_nonneg_right hd' hA.le
  rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [ceiling] <;> constructor
    <;> try constructor
  all_goals linarith

theorem Side.narrow (hs : Side b A e j) (h : t ∈ Icc (b-A) b)
    (hi : δ*A ≤ j*(t-e)) : t ∈ Icc (ceiling b A δ j-(1-δ)*A) (ceiling b A δ j) := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [ceiling] <;>
    constructor <;> linarith [h.1,h.2]

theorem Side.previous {e' j' : ℝ} (hs : Side (ceiling b A δ j) ((1-δ)*A) e' j')
    (hd : 0 < δ) (hA : 0 < A) :
    ∃ a, Side b A a j' ∧ ∀ w : ℝ, j'*(w-a)-δ*A ≤ j'*(w-e') := by
  have h := mul_pos hd hA
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨b-A,.inl ⟨rfl,rfl⟩,fun w => ?_⟩
    unfold ceiling
    split <;> linarith
  refine ⟨b,.inr ⟨rfl,rfl⟩,fun w => ?_⟩
  unfold ceiling
  split <;> linarith

namespace Reduction
include hd
omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem shrink : 1-δ ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [hd.pos,hd.cap]

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem close_tails (hε : 0 < ε) (hr : 0 < R) (hA : 0 < A) :
    ε * (A/R^sF) + δ*A*(tailC μ/(R*shrinkFactor E)^sF) ≤
      ε * ((1-δ)*A/(R*shrinkFactor E)^sF) := by
  have hf := shrinkFactor_pos E
  have hx := mul_le_mul_of_nonneg_left hd.cap hε.le
  have hS := mul_le_mul_of_nonneg_left (timeFactor_le E) hε.le
  have hy : ε*shrinkFactor E^sF + δ*tailC μ ≤ ε*(1-δ) := by
    linarith only [hε,hx,hd.tails,hS]
  have h := mul_le_mul_of_nonneg_right hy (by positivity :
    0 ≤ A / (R^sF * shrinkFactor E^sF))
  rw [Real.mul_rpow hr.le hf.le]
  convert h using 1 <;> field_simp

end Reduction

end

/-! ## Control of both hostile tails after the one-sided reduction -/

section
theorem Band.recenter (hd : Reduction μ q ε δ) (hε : 0 < ε) (hr : 0 < R) (hA : 0 < A)
    (hv : Limited μ v) (hb : Band μ z R b A ε v) (hs : Side b A e j)
    (hI : ∀ᵐ x ∂μ, x ∈ ball z (R/4) → A*(ε/2)^q ≤ gap e j v x) :
    Band μ z (R*shrinkFactor E) (ceiling b A δ j) ((1-δ)*A) ε v := by
  have hsR := mul_le_mul_of_nonneg_left (shrinkFactor_le E) hr.le
  have hsP := shrinkFactor_pos E
  constructor
  · filter_upwards [hI,hb.inside] with x hx hx'
    intro hy
    apply E6Fifth.Side.narrow hs (hx' (ball_subset_ball (by linarith : R*shrinkFactor E ≤ R) hy))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hd.reach hA.le).trans
      (hx (ball_subset_ball (by linarith : R*shrinkFactor E ≤ R/4) hy))
  intro e' j' hs'
  obtain ⟨a,ha,h⟩ := E6Fifth.Side.previous hs' hd.pos hA
  have hf := shift_burden hr (by positivity : 0 < R*shrinkFactor E) (hv.gap a j') (hv.gap e' j')
    ((hb.gaps ha).mono fun _ hx h => (hx h).1) (mul_nonneg hd.pos.le hA.le)
    (Eventually.of_forall fun x => h (v x))
  exact hf.trans ((add_le_add (hb.tails ha) le_rfl).trans (hd.close_tails hε hr hA))

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem base_band (hε : 0 < ε) (hr : 0 < R) (hA : 0 < A)
    (hv : ∀ᵐ x ∂μ, v x ∈ Icc (0:ℝ) A) :
    Band μ z R A A ε v := by
  have h₁ : ∀ᵐ x ∂μ, v x ∈ Icc (A-A) A := by simpa using hv
  refine ⟨h₁.mono fun _ hx _ => hx,?_⟩
  intro e j hs
  have he : burden μ z R (gap e j v) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₁] with x hx
    change exterior z R x * max (-(j*(v x-e))) 0 = 0
    rw [max_eq_right (neg_nonpos.mpr (hs.gap hx).1),mul_zero]
  rw [he]
  positivity

end

/-! ## Rounding a terminal cylinder on the implicit time grid -/

section
def first (h s : ℝ) := ⌈s/h⌉₊

theorem first_bounds (hh : 0 < h) (hs : 0 ≤ s) :
    (first h s:ℝ)*h ∈ Ico s (s+h) := by
  unfold first
  refine ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _),?_⟩
  have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hs hh.le)) hh
  rwa [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at ht

theorem grid_slice (hh : 0 < h) (ht : s ≤ t) (hd : h ≤ s/4)
    (hi : i*h ∈ Icc (t-s/4) t) :
    ∃ n : ℕ, first h (t-s) + n = i ∧ (n:ℝ)*h ∈ Icc (s/2) s ∧
      ∀ k ≤ n, ((first h (t-s) + k : ℕ):ℝ)*h ∈ Icc (t-s) t := by
  let j := first h (t-s)
  have hf := first_bounds hh (sub_nonneg.mpr ht)
  have hj : j ≤ i := by
    unfold j first
    rw [Nat.ceil_le,div_le_iff₀ hh]
    linarith [hi.1]
  refine ⟨i-j,Nat.add_sub_of_le hj,?_,?_⟩
  · rw [Nat.cast_sub hj,sub_mul]
    unfold j
    constructor <;> linarith [hi.1,hi.2,hf.1,hf.2]
  intro k hk
  have hk' : first h (t-s)+k ≤ i := (Nat.add_le_add_left hk j).trans_eq (Nat.add_sub_of_le hj)
  constructor
  · apply hf.1.trans
    exact mul_le_mul_of_nonneg_right (by simp) hh.le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hh.le).trans hi.2

def Cylinder (μ : Measure E) (z : E) (p κ ε R b A t h : ℝ) (V : ℕ → E → ℝ) : Prop :=
  ∀ i : ℕ, i*h ∈ Icc (t-span E p b κ R) t → Band μ z R b A ε (V i)

def Cutoffs (μ : Measure E) (c K : ℝ) : Prop :=
  ∀ R > (0:ℝ), ∀ z : E, ∃ φ, Cutoff μ c K R z φ

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Cutoffs.nested (hw : Cutoffs μ c K) (z : E) (hr : 0 < R) :
    ∃ φ ψ, Cutoff μ c K R z φ ∧ Window μ (orderAt E) c K (R/2) z ψ := by
  obtain ⟨φ,hφ⟩ := hw R hr z
  obtain ⟨ψ,hψ⟩ := hw (2*R) (by positivity) z
  unfold Cutoff at hψ
  rw [show 2*R/4=R/2 by ring] at hψ
  exact ⟨φ,ψ,hφ,hψ⟩

end

/-! ## A strict contraction on backward cylinders for sufficiently fine grids -/

section
variable (hd : Reduction μ q ε δ)

variable (hc : Plan μ c K p q (leftMass μ p) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hu : Track μ p c h U V)

include hd hc hw hr hh hA hu

theorem contract (hb : A ≤ b) (ht : span E p b κ R ≤ t) (hf : h ≤ span E p b κ R / 4)
    (hC : Cylinder μ z p κ ε R b A t h V) :
    ∃ b', (1-δ)*A ≤ b' ∧
      span E p b' κ (R*shrinkFactor E) ∈ Icc (fraction E p * span E p b κ R) (span E p b κ R / 4) ∧
      Cylinder μ z p κ ε (R*shrinkFactor E) b' ((1-δ)*A) t h V := by
  obtain ⟨φ,ψ,hφ,hψ⟩ := hw.nested z hr
  let k := first h (t-span E p b κ R)
  obtain ⟨e,j,hs,hI⟩ := choose_side hφ hr (hu.profile k).state hc.exponents.1 hA hb
  obtain ⟨hb',ha'⟩ := E6Fifth.Side.bounds hs hd.pos hd.cap hA hb
  have hT := span_shrink E hc.exponents.1 hc.length hr (hA.trans_le hb) hb'
  refine ⟨_,ha',hT,?_⟩
  intro i hi
  have hi' : i*h ∈ Icc (t-span E p b κ R/4) t :=
    ⟨(sub_le_sub_left hT.2 t).trans hi.1,hi.2⟩
  obtain ⟨n,he,hn,hj⟩ := grid_slice hh ht hf hi'
  have hV : ∀ l ≤ n, Band μ z R b A ε (V (k+l)) := fun l hl => hC _ (hj l hl)
  subst i
  have hv := hV n le_rfl
  exact hv.recenter hd hc.gain hr hA (hu.profile (k+n)).pressure_bound hs
    (hc.improve (U:=fun l => U (k+l)) (V:=fun l => V (k+l)) (n:=n)
      hφ hr hh hA hb hs (hu.drop k) hV hI hψ hn)

#print axioms contract

end

/-! ## Uniform finite-depth oscillation control on implicit grids -/

section
variable (hd : Reduction μ q ε δ)

variable (hc : Plan μ c K p q (leftMass μ p) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hu : Track μ p c h U V)

def radius (E : Type*) [FractionalOrder E] (R : ℝ) (n : ℕ) := shrinkFactor E^n * R

def interval (E : Type*) [FractionalOrder E] (p b κ R : ℝ) (n : ℕ) := fraction E p ^ n * span E p b κ R

theorem interval_pos (E : Type*) [FractionalOrder E] (p : ℝ) (hb : 0 < b) (hk : 0 < κ) (hr : 0 < R) (n : ℕ) :
    0 < interval E p b κ R n :=
  mul_pos (pow_pos (fraction_pos E p) _) (span_pos E p hb hk hr)

theorem interval_next (E : Type*) [FractionalOrder E] (p b κ R : ℝ) (n : ℕ) :
    interval E p b κ R (n+1) = fraction E p * interval E p b κ R n := by
  unfold interval
  rw [pow_succ',mul_assoc]

theorem radius_pos (E : Type*) [FractionalOrder E] (hr : 0 < R) (n : ℕ) : 0 < radius E R n := by
  have := shrinkFactor_pos E
  unfold radius
  positivity

include hd hc hw hr hh hA hu

theorem iterate (ht : span E p A κ R ≤ t) (hf : h ≤ interval E p A κ R n/4)
    (hV : ∀ i, ∀ᵐ x ∂μ, V i x ∈ Icc (0:ℝ) A) :
    ∃ b, (1-δ)^n*A ≤ b ∧
      span E p b κ (radius E R n) ∈ Icc (interval E p A κ R n) t ∧
      Cylinder μ z p κ ε (radius E R n) b ((1-δ)^n*A) t h V := by
  have hp := hc.exponents.1
  have hξ := fraction_pos E p
  induction n with
  | zero =>
    simp only [radius,interval,pow_zero,one_mul]
    exact ⟨A,le_rfl,⟨le_rfl,ht⟩,fun i _ => base_band hc.gain hr hA (hV i)⟩
  | succ n ih =>
    have hi := interval_pos E p hA hc.length hr n
    have ho : h ≤ interval E p A κ R n/4 := by
      rw [interval_next] at hf
      linarith only [hi,hf,mul_le_mul_of_nonneg_right (fraction_le E hp) hi.le]
    obtain ⟨b,hb,hT,hC⟩ := ih ho
    have hA' := mul_pos (pow_pos hd.shrink.1 n) hA
    obtain ⟨b',hb',hT',hC'⟩ := contract hd hc hw (radius_pos E hr n) hh hA' hu hb
      hT.2 (ho.trans (by linarith [hT.1])) hC
    have he : radius E R (n+1) = radius E R n * shrinkFactor E := by unfold radius; rw [pow_succ]; ring
    rw [he,interval_next,pow_succ',mul_assoc]
    exact ⟨b',hb',⟨(mul_le_mul_of_nonneg_left hT.1 hξ.le).trans hT'.1,
      hT'.2.trans (by linarith [hT.1,hT.2])⟩,hC'⟩

#print axioms iterate

end

end NonLocalLib.Application.E6Fifth
