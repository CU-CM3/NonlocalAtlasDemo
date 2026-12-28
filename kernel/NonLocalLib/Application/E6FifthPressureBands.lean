module

public import NonLocalLib.Application.E5ParabolicRates
public import NonLocalLib.Application.E6FifthComparisonSteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · An intrinsic pressure improvement

Retain part of the initial mass on a window of length κ b^(p−1) R^σ.
The constants are chosen before the datum, time step and radius.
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

/-! ## Dimensionless choices for one-sided pressure improvement -/

section
def span (E : Type*) [FractionalOrder E] (p b κ R : ℝ) := κ*b^(p-1)*R^(orderAt E)

theorem span_pos (E : Type*) [FractionalOrder E] (p : ℝ) (hb : 0 < b) (hk : 0 < κ) (hR : 0 < R) :
    0 < span E p b κ R := by unfold span; positivity

def leftMass (μ : Measure E) (p : ℝ) := lower p / 2 * (1/4:ℝ)^dim * vol μ

omit [BorelSpace E] [Nontrivial E] in
omit [FractionalOrder E] in
theorem leftMass_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p) :
    0 < leftMass μ p := by
  have := vol_pos μ
  have := lower_pos hp
  unfold leftMass
  positivity

structure Plan (μ : Measure E) (c K p q B κ ε : ℝ) : Prop where
  jump : 0 < c
  cost : 0 < K
  exponents : PowerPair p q
  quota : 0 < B
  length : 0 < κ
  loss : κ * expense μ c K ≤ B/2
  gain : 0 < ε
  small : ε ≤ 1/2
  balance : ∃ τ D : ℝ, 0 < τ ∧ τ ≤ 1/2 ∧
    speed p q*τ*vol μ ≤ B/4 ∧ D = B/4*τ^q / price p ∧
    ε*((4:ℝ)^sF*K) + speed p q*(ε/κ) < 2*c*((D-ε*vol μ)/spread E - spread E*ε)

omit [BorelSpace E] [Nontrivial E] in
theorem plan_for (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hK : 0 < K)
    (hpq : PowerPair p q) (hB : 0 < B) (hk : 0 < κ) (hl : κ * expense μ c K ≤ B/2) :
    ∃ ε, Plan μ c K p q B κ ε := by
  have hs := hpq.speed_pos
  have hv := vol_pos μ
  let τ := min (1/2) (B/4 / (speed p q * vol μ))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : speed p q * τ * vol μ ≤ B/4 := by
    rw [mul_comm (speed p q),mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let D := B/4*τ^q/price p
  have hp := price_pos hpq.1
  have hd : 0 < D := by unfold D; positivity
  have he := spread_pos E
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0,
      x*((4:ℝ)^sF*K)+speed p q*(x/κ) < 2*c*((D-x*vol μ)/spread E-spread E*x) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply Filter.Tendsto.eventually_lt
      (show ContinuousAt (fun x : ℝ => x*((4:ℝ)^sF*K)+speed p q*(x/κ)) 0 by fun_prop)
      (show ContinuousAt (fun x : ℝ => 2*c*((D-x*vol μ)/spread E-spread E*x)) 0 by fun_prop)
    simp only [zero_mul,zero_div,mul_zero,add_zero,sub_zero]
    positivity
  have h' : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h'' := (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨ε,hε,he',he''⟩ := (h.and (h'.and h'')).exists
  exact ⟨ε,hc,hK,hpq,hB,hk,hl,he',he'',τ,D,ht,min_le_left _ _,ht',rfl,hε⟩

end

/-! ## Pressure bands along an oriented discrete trajectory -/

section
variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

structure Profile (μ : Measure E) (p : ℝ) (u v : E → ℝ) : Prop where
  state : Limited μ u
  pressure_bound : Limited μ v
  graph : ∀ᵐ x ∂μ, 0 ≤ v x ∧ u x = v x ^ p

structure Track (μ : Measure E) (p c h : ℝ) (U V : ℕ → E → ℝ) : Prop where
  profile : ∀ n, Profile μ p (U n) (V n)
  step : ∀ n e j, March μ c h (gap (e^p) j (U n)) (gap (e^p) j (U (n+1)))
    (gap e j (V (n+1)))

structure Band (μ : Measure E) (z : E) (R b A ε : ℝ) (v : E → ℝ) : Prop where
  inside : ∀ᵐ x ∂μ, x ∈ ball z R → v x ∈ Icc (b-A) b
  tails : ∀ {e j}, Side b A e j → burden μ z R (gap e j v) ≤ ε * (A/R^sF)

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Band.gaps (hb : Band μ z R b A ε v) (hs : Side b A e j) :
    ∀ᵐ x ∂μ, x ∈ ball z R → gap e j v x ∈ Icc (0:ℝ) A := by
  filter_upwards [hb.inside] with x hx
  exact fun h => hs.gap (hx h)

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Track.drop (ht : Track μ p c h U V) (i : ℕ) :
    Track μ p c h (fun n => U (i+n)) (fun n => V (i+n)) :=
  ⟨fun n => ht.profile (i+n),fun n => ht.step (i+n)⟩

theorem choose_side (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hu : Limited μ u)
    (hp : 0 < p) (hA : 0 < A) (hb : A ≤ b) :
    ∃ e j, Side b A e j ∧
      leftMass μ p * (R^dim * gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j u) φ := by
  let a := b-A
  let f := gap (a^p) 1 u
  let g := gap (b^p) (-1) u
  have hi := cutoff_int hw
  have he : E5Tests.dual μ f φ + E5Tests.dual μ g φ = (b^p - a^p) * (∫ x, φ x ∂μ) := by
    unfold E5Tests.dual
    rw [← integral_add ((hu.gap _ _).multiply hi) ((hu.gap _ _).multiply hi),
      ← integral_const_mul]
    congr 1
    ext x
    simp only [gap]
    ring
  have h := mul_le_mul (span_lower hp hA hb) (cut_mass hw hr).1
    (mul_nonneg (by positivity) (vol_pos μ).le)
    (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hb) (sub_le_self _ hA.le) hp.le))
  have h' : 2*(leftMass μ p * (R^dim * gauge p b A)) ≤
      E5Tests.dual μ f φ + E5Tests.dual μ g φ := by
    rw [he]
    apply le_trans _ h
    unfold leftMass gauge
    rw [div_pow,one_pow,div_pow]
    exact le_of_eq (by ring)
  by_cases hl : leftMass μ p * (R^dim * gauge p b A) ≤ E5Tests.dual μ f φ
  · exact ⟨a,1,.inl ⟨rfl,rfl⟩,hl⟩
  exact ⟨b,-1,.inr ⟨rfl,rfl⟩,show _ ≤ E5Tests.dual μ g φ by linarith only [hl,h']⟩

end

/-! ## Recovering pressure mass from an oriented integral of the state -/

section
variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

theorem convert_mass (hw : Cutoff μ c K R z φ) (hr : 0 < R)
    (hu : Profile μ p u v) (hV : Band μ z R b A ε v) (hs : Side b A e j)
    (hpq : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) :
    E5Tests.dual μ (gap (e^p) j u) φ ≤ speed p q * gauge p b A * τ * (R^dim * vol μ) +
      price p * b^(p-1) / τ^q * (∫ x in ball z R, gap e j v x ∂μ) := by
  let : IsFiniteMeasure (μ.restrict (ball z R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := (hu.state.gap (e^p) j).multiply (cutoff_int hw)
  have hg := ((hu.pressure_bound.gap e j).on_ball z R).const_mul (price p*b^(p-1)/τ^q)
  have hf := integrable_const (μ:=μ.restrict (ball z R)) (speed p q*gauge p b A*τ)
  have hm := (integrable_indicator_iff measurableSet_ball).mpr (hf.add hg)
  refine (integral_mono_ae hi hm ?_).trans_eq ?_
  · filter_upwards [hu.graph,hV.inside] with x hx hy
    by_cases hz : x ∈ ball z R
    · rw [indicator_of_mem hz]
      change gap (e^p) j u x * φ x ≤ _ + _
      rw [gap,hx.2]
      exact (mul_le_of_le_one_right (hs.value hpq.1 hb (hy hz)).1 (hw.range x).2).trans
        (hs.convert hpq hA hb ht ht' (hy hz))
    rw [indicator_of_notMem hz,cutoff_zero hw (fun hh => hz (ball_subset_ball (by linarith : R/2 ≤ R) hh)),
      mul_zero]
  rw [integral_indicator measurableSet_ball]
  simp only [Pi.add_apply]
  rw [integral_add hf hg,setIntegral_const,smul_eq_mul,volume_ball μ hr,integral_const_mul,
    mul_comm (R^dim * vol μ)]

theorem mass_min (hw : Cutoff μ c K R z φ) (hr : 0 < R)
    (hu : Profile μ p u v) (hV : Band μ z R b A ε v) (hs : Side b A e j)
    (hpq : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hτ : speed p q*τ*vol μ ≤ B/4)
    (hW : B/2 * (R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j u) φ) :
    B/4*τ^q/price p * (R^dim*A) ≤ ∫ x in ball z R, gap e j v x ∂μ := by
  have hg := gauge_pos p hA hb
  have hP := price_pos hpq.1
  have hb' := hA.trans_le hb
  have hm := hW.trans (convert_mass hw hr hu hV hs hpq hA hb ht ht')
  apply le_of_mul_le_mul_left _ (by positivity : 0 < price p*b^(p-1)/τ^q)
  have he : price p*b^(p-1)/τ^q*(B/4*τ^q/price p * (R^dim*A)) =
      B/4*(R^dim*gauge p b A) := by unfold gauge; field_simp
  rw [he]
  linarith only [hm,mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ R^dim * gauge p b A)]

end

/-! ## The pressure integral pays for the space and time cutoffs -/

section
variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable (hc : Plan μ c K p q B κ ε)

theorem reward_min (hr : 0 < R) (hu : Limited μ u)
    (hd : d ≤ ε*A) (ht : burden μ z R u ≤ ε * (A/R^sF))
    (hm : D * (R^dim*A) ≤ ∫ x in ball z R, u x ∂μ) :
    ((D-ε*vol μ)/spread E-spread E*ε)*(A/R^sF) ≤ ∫ x, reward z R d u x ∂μ := by
  have hs := spread_pos E
  have hv := vol_pos μ
  rw [(reward_int hu hr).2]
  apply le_trans _ (sub_le_sub
    (mul_le_mul_of_nonneg_right (sub_le_sub hm (mul_le_mul_of_nonneg_right hd
      (by positivity))) (floor_pos E hr).le) (mul_le_mul_of_nonneg_left ht hs.le))
  unfold floorK
  exact le_of_eq (by field_simp)

namespace Plan
include hc

theorem margin (hw : Cutoff μ c K R z φ) (hr : 0 < R)
    (hu : Profile μ p u v) (hV : Band μ z R b A ε v) (hs : Side b A e j)
    (hA : 0 < A) (hb : A ≤ b) (hd : d ≤ ε*A)
    (hW : B/2 * (R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j u) φ) :
    d*((4:ℝ)^sF*K/R^sF) + speed p q*(ε/κ)*(A/R^sF) < 2*c*(∫ x, reward z R d (gap e j v) x ∂μ) := by
  obtain ⟨τ,D,ht,ht',ht'',rfl,hε⟩ := hc.balance
  have hK := hc.cost
  have hm := mass_min hw hr hu hV hs hc.exponents hA hb ht ht' ht'' hW
  have hf := reward_min hr (hu.pressure_bound.gap _ _) hd (hV.tails hs) hm
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num) hc.jump.le))
  rw [← mul_assoc]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hε (by positivity))
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (4:ℝ)^sF*K/R^sF)).trans_eq
    (by ring)) le_rfl

end Plan

end

/-! ## Accumulated loss through the intrinsic time window -/

section
variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable (hc : Plan μ c K p q B κ ε)

variable (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hb : A ≤ b) (hs : Side b A e j)
    (hu : Track μ p c h U V)
    (hV : ∀ i ≤ n, Band μ z R b A ε (V i))
    (hW : B * (R^finrank ℝ E*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U 0)) φ)

namespace Plan
include hc hw hr hh hA hs hu hV hW

theorem budget :
    B * (R^dim*gauge p b A) - n*h*(expense μ c K * (R^dim*A/R^sF)) ≤
      E5Tests.dual μ (gap (e^p) j (U n)) φ := by
  induction n with
  | zero => simpa using hW
  | succ n ih =>
    have hv := hV _ le_rfl
    have he := (hv.tails hs).trans (mul_le_of_le_one_left (div_nonneg hA.le (Real.rpow_nonneg hr.le _))
      (by linarith only [hc.small] : ε ≤ 1))
    have h₀ := hu.profile n
    have h₁ := hu.profile (n+1)
    refine le_trans ?_ (march_estimate hw hr hc.jump hA hh (h₁.pressure_bound.gap _ _)
      (hv.gaps hs) he (hu.step n e j) (h₁.state.gap _ _) (h₀.state.gap _ _))
    specialize ih (fun i hi => hV i (Nat.le_succ_of_le hi))
    rw [Nat.cast_succ]
    linarith only [ih]

include hb in
theorem retain (hn : n*h ≤ span E p b κ R) :
    B/2 * (R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U n)) φ := by
  have hg := gauge_pos p hA hb
  have he := expense_pos μ hc.jump hc.cost
  refine le_trans ?_ (hc.budget hw hr hh hA hs hu hV hW)
  have ht := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ expense μ c K*(R^dim*A/R^sF))
  have hx : span E p b κ R*(expense μ c K*(R^dim*A/R^sF)) =
      κ * expense μ c K * (R^dim*gauge p b A) := by
    unfold span gauge
    field_simp
  rw [hx] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hc.loss (by positivity : 0 ≤ R^dim*gauge p b A)]

#print axioms budget
#print axioms retain
end Plan

end

/-! ## A normalized increase of the pressure bound -/

section
variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable (hc : Plan μ c K p q B κ ε)

variable (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hb : A ≤ b) (hs : Side b A e j)
    (hu : Track μ p c h U V)
    (hV : ∀ i ≤ n, Band μ z R b A ε (V i))
    (hW : B * (R^finrank ℝ E*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U 0)) φ)

namespace Plan
include hc hw hr hh hA hb hs

theorem raise (ht : Track μ p c h U V) (hn : Band μ z R b A ε (V (i+1)))
    (hψ : Window μ (orderAt E) c K (R/2) z ψ) (h₀ : 0 ≤ s) (hle : s ≤ t) (h₁ : t ≤ ε)
    (hd : t-s = ε*h/span E p b κ R)
    (hI : B/2*(R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U (i+1))) φ)
    (hi : ∀ᵐ x ∂μ, x ∈ ball z R → A*s^q*φ x ≤ gap e j (V i) x) :
    ∀ᵐ x ∂μ, x ∈ ball z R → A*t^q*φ x ≤ gap e j (V (i+1)) x := by
  have ht₀ := h₀.trans hle
  have hp := hc.exponents
  have hk := hc.length
  have hε := hc.gain
  have hb' := hA.trans_le hb
  have ht' := h₁.trans hc.small
  have hV := ht.profile (i+1)
  have hw' : Touch μ c K R z (A*t^q) φ ψ (gap e j (V (i+1))) :=
    ⟨hw,hψ,by positivity,hr,(hn.gaps hs).mono fun _ h hh' => (h hh').1⟩
  have hl : A*t^q ≤ ε*A := by
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left
      ((power_unit hp.2.1 ⟨ht₀,by linarith⟩).trans h₁) hA.le
  refine hw'.advance hh hc.jump (hV.pressure_bound.gap _ _) (ht.step i e j)
    ((ht.profile i).state.gap _ _) (hV.state.gap _ _) ?_
    (hc.margin hw hr hV hn hs hA hb hl hI)
  filter_upwards [hi,hV.graph,(ht.profile i).graph] with x hx hx' hx''
  intro hy hδ
  have hx₀ := hx (ball_subset_ball (by linarith : R/2 ≤ R) hy)
  rw [gap,gap,hx'.2,hx''.2]
  apply (hs.between hp hA hb (hw.range x) h₀ hle ht' hx''.1 hx'.1 hx₀
    (sub_pos.mp hδ).le).trans_eq
  rw [hd]
  unfold span gauge
  field_simp

end Plan

end

/-! ## One-sided improvement in the latter half of an intrinsic window -/

section
variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable (hc : Plan μ c K p q B κ ε)

variable (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hb : A ≤ b) (hs : Side b A e j)
    (hu : Track μ p c h U V)
    (hV : ∀ i ≤ n, Band μ z R b A ε (V i))
    (hW : B * (R^finrank ℝ E*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U 0)) φ)

namespace Plan
include hc hw hr hh hA hb hs hu hV hW

theorem propagate (hψ : Window μ (orderAt E) c K (R/2) z ψ) (hn : n*h ≤ span E p b κ R) :
    ∀ᵐ x ∂μ, x ∈ ball z R →
      A*(ε*(n*h)/span E p b κ R)^q*φ x ≤ gap e j (V n) x := by
  have ht := span_pos E p (hA.trans_le hb) hc.length hr
  have hε := hc.gain
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_div,
      Real.zero_rpow (zero_lt_one.trans_le hc.exponents.2.1).ne']
    exact ((hV 0 le_rfl).gaps hs).mono fun _ hx h => (hx h).1
  | succ n ih =>
    have hn' : (n:ℝ)*h ≤ (n.succ:ℝ)*h :=
      mul_le_mul_of_nonneg_right (by simp) hh.le
    refine hc.raise hw hr hh hA hb hs hu (hV _ le_rfl) hψ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hε.le) ht.le)
      ((div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left hn hε.le)) ?_
      (hc.retain hw hr hh hA hb hs hu hV hW hn)
      (ih (fun i hi => hV i (Nat.le_succ_of_le hi)) (hn'.trans hn))
    rw [Nat.cast_succ]
    ring

theorem improve (hψ : Window μ (orderAt E) c K (R/2) z ψ)
    (hn : n*h ∈ Icc (span E p b κ R/2) (span E p b κ R)) :
    ∀ᵐ x ∂μ, x ∈ ball z (R/4) → A*(ε/2)^q ≤ gap e j (V n) x := by
  have ht := span_pos E p (hA.trans_le hb) hc.length hr
  have hε := hc.gain
  have hd : ε/2 ≤ ε*(n*h)/span E p b κ R := by
    rw [le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left hn.1 hε.le]
  filter_upwards [hc.propagate hw hr hh hA hb hs hu hV hW hψ hn.2] with x hx
  intro hy
  specialize hx (ball_subset_ball (by linarith : R/4 ≤ R) hy)
  rw [hw.inside x hy,mul_one] at hx
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd
    (zero_le_one.trans hc.exponents.2.1)) hA.le).trans hx

#print axioms improve
end Plan

end

end NonLocalLib.Application.E6Fifth
