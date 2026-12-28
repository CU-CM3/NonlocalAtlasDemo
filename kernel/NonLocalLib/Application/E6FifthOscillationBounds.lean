module

public import NonLocalLib.Application.E5ParabolicInverse
public import NonLocalLib.Application.E5ParabolicPressure
public import NonLocalLib.Application.E6FifthContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Hölder estimates on positive-time strips

Pass to the trajectory on a common Euler mesh. Use the graph support
and pressure estimates of E5, which are independent of the order.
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
open E5Parabolic (Narrow field field_range pressure_cont field_limit PowerPair pair select_exponent exponent_mem Realized inverse_bound inverseRate_pos geometric_bound)
open E6MildTests E6Conservation E12Energy E5Tests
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

/-! ## Simultaneous spatial oscillation at any two time layers in a cylinder -/

section
variable (hd : Reduction μ q ε δ)

variable (hc : Plan μ c K p q (leftMass μ p) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hu : Track μ p c h U V)

include hd hc hw hr hh hA hu

theorem discrete_oscillation (ht : span E p A κ R ≤ t) (hf : h ≤ interval E p A κ R n/4)
    (hV : ∀ i, ∀ᵐ x ∂μ, V i x ∈ Icc (0:ℝ) A)
    (hi : i*h ∈ Icc (t-interval E p A κ R n) t)
    (hl : l₀*h ∈ Icc (t-interval E p A κ R n) t) :
    Narrow μ z (radius E R n) ((1-δ)^n*A) (V i) (V l₀) := by
  obtain ⟨b,_,hT,hC⟩ := iterate (z:=z) hd hc hw hr hh hA hu ht hf hV
  have hi' := (hC i ⟨(sub_le_sub_left hT.1 _).trans hi.1,hi.2⟩).inside
  have hl' := (hC l₀ ⟨(sub_le_sub_left hT.1 _).trans hl.1,hl.2⟩).inside
  refine ⟨{x | (x ∈ ball z (radius E R n) → V i x ∈ Icc (b-(1-δ)^n*A) b) ∧
    (x ∈ ball z (radius E R n) → V l₀ x ∈ Icc (b-(1-δ)^n*A) b)},hi'.and hl',?_⟩
  intro x hx hx' y hy hy'
  have h₁ := hx.1 hx'
  have h₂ := hy.2 hy'
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

#print axioms discrete_oscillation

end

/-! ## The existing Euler resolvent furnishes the required pressure trajectory -/

section
open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem profile_of (hm : 0 < m) (hx : 0 ≤ᵐ[μ] (x₀ : E → ℝ)) (hB : Cap μ x₀ B) :
    Profile μ m⁻¹ x₀ (field m x₀) := by
  have hi := (Lp.stronglyMeasurable x₀).measurable
  refine ⟨⟨hi,B,hB⟩,⟨(pressure_cont hm).measurable.comp hi,B^m,?_⟩,?_⟩
  · filter_upwards [field_range hm hx hB] with x ha
    exact (abs_of_nonneg ha.1).trans_le ha.2
  filter_upwards [hx,field_range hm hx hB] with x hx ha
  refine ⟨ha.1,?_⟩
  change 0 ≤ x₀ x at hx
  rw [field,Function.comp_apply,E6Dissipation.pos_pressure hm hx,Real.rpow_rpow_inv hx hm.ne']

structure Flow (μ : Measure E) (c m : ℝ) (J : Resolver μ)
    (F : ℝ≥0 → bounded μ → bounded μ) : Prop where
  jump : 0 < c
  power : 0 < m
  solve : Stationary μ (jumps μ (orderAt E) c) m J
  dense : Approx J
  limit : Limit J F

structure Datum (μ : Measure E) (B : ℝ) (w₀ : bounded μ) : Prop where
  pos : 0 < B
  sign : 0 ≤ᵐ[μ] (w₀.val : E → ℝ)
  bound : Cap μ w₀.val B

def layer (J : Resolver μ) (w₀ : bounded μ) (h : ℝ) (n : ℕ) : Lp ℝ 1 μ :=
  ((J h)^[n] w₀).val

namespace Flow
variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)
include hf hb

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem levels (hh : 0 < h) (n : ℕ) :
    0 ≤ᵐ[μ] (layer J w₀ h n : E → ℝ) ∧ Cap μ (layer J w₀ h n) B := by
  refine ⟨?_,E6EulerConvergence.cap hf.power hf.solve hh _ hb.pos.le hb.bound n⟩
  induction n with
  | zero => exact hb.sign
  | succ n ih =>
    obtain ⟨G,hG⟩ := hf.solve h hh ((J h)^[n] w₀)
    rw [layer,Function.iterate_succ_apply']
    exact E6Elliptic.nonnegative hf.power hh (L1.integrable_coeFn _) hG ih

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem pressure_track (hh : 0 < h) :
    Track μ m⁻¹ c h (fun n => layer J w₀ h n) (fun n => field m (layer J w₀ h n)) := by
  constructor
  · exact fun n => profile_of hf.power (hf.levels hb hh n).1 (hf.levels hb hh n).2
  intro n e j
  obtain ⟨G,hG⟩ := hf.solve h hh ((J h)^[n] w₀)
  unfold layer
  rw [Function.iterate_succ_apply']
  exact march_law hf.power hG (L1.integrable_coeFn _) e j (e^(m⁻¹))

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem fields (hh : 0 < h) (n : ℕ) :
    ∀ᵐ x ∂μ, field m (layer J w₀ h n) x ∈ Icc (0:ℝ) (B^m) :=
  field_range hf.power (hf.levels hb hh n).1 (hf.levels hb hh n).2

end Flow

end

/-! ## Convergence of the time samples on one common mesh -/

section
open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

def stepSize (n : ℕ) := E6Mild.width 1 n

def index (s : ℝ≥0) (n : ℕ) := ⌊(s:ℝ)/stepSize n⌋₊

theorem stepSize_pos (n : ℕ) : 0 < stepSize n := width_pos one_pos n

theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) := width_zero 1

theorem sample_bounds (s : ℝ≥0) (n : ℕ) :
    (index s n:ℝ)*stepSize n ∈ Icc ((s:ℝ)-stepSize n) (s:ℝ) := by
  have hh := stepSize_pos n
  unfold index
  refine ⟨?_,(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg s.coe_nonneg hh.le))⟩
  have hi := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((s:ℝ)/stepSize n))
  linarith only [hi]

theorem common_mesh (s : ℝ≥0) : Mesh s stepSize (index s) := by
  refine ⟨stepSize_pos,stepSize_zero,?_⟩
  have ht := tendsto_const_nhds (x:=(s:ℝ)) (f:=atTop (α:=ℕ))
  have hs := ht.sub stepSize_zero
  rw [sub_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht
    (fun n => (sample_bounds s n).1) (fun n => (sample_bounds s n).2)

def sample (J : Resolver μ) (w₀ : bounded μ) (s : ℝ≥0) (n : ℕ) :=
  layer J w₀ (stepSize n) (index s n)

namespace Flow
include hf

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mesh (s : ℝ≥0) (f : bounded μ) : Tendsto (sample J f s) atTop (𝓝 (F s f).val) :=
  hf.limit.mesh hf.power hf.solve hf.dense (common_mesh s) f

include hb
omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem bounds (s : ℝ≥0) :
    0 ≤ᵐ[μ] ((F s w₀).val : E → ℝ) ∧ Cap μ (F s w₀).val B := by
  have ht := hf.mesh s w₀
  obtain ⟨i,_,hi⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨?_,E6StepIteration.closed ht
    (Eventually.of_forall fun n => (hf.levels hb (stepSize_pos n) (index s n)).2)⟩
  have hx : ∀ n, 0 ≤ᵐ[μ] (sample J w₀ s n : E → ℝ) :=
    fun n => (hf.levels hb (stepSize_pos n) (index s n)).1
  filter_upwards [hi,ae_all_iff.mpr hx] with x hx hy
  exact ge_of_tendsto hx (Eventually.of_forall fun n => hy (i n))

end Flow

end

/-! ## Oscillation of the actual trajectory on positive-time cylinders -/

section
open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

variable (hd : Reduction μ q ε δ)
    (hc : Plan μ c K m⁻¹ q (leftMass μ m⁻¹) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R)

theorem in_window (hi : (s₀:ℝ) ∈ Icc (t-L/2) t) (hh : stepSize i ≤ L/4) :
    (index s₀ i : ℝ) * stepSize i ∈ Icc (t-L) t := by
  have hs := sample_bounds s₀ i
  exact ⟨by linarith [stepSize_pos i,hi.1,hs.1],hs.2.trans hi.2⟩

namespace Flow
include hf hb hd hc hw hr

theorem oscillation (ht : span E m⁻¹ (B^m) κ R ≤ t)
    (hs : (s₀:ℝ) ∈ Icc (t-interval E m⁻¹ (B^m) κ R n/2) t)
    (hs' : (s₁:ℝ) ∈ Icc (t-interval E m⁻¹ (B^m) κ R n/2) t) :
    Narrow μ z (radius E R n) ((1-δ)^n*(B^m))
      (field m (F s₀ w₀).val) (field m (F s₁ w₀).val) := by
  have ha := Real.rpow_pos_of_pos hb.pos m
  have hi := interval_pos E m⁻¹ ha hc.length hr n
  refine field_limit hf.power (hf.mesh s₀ w₀) (hf.mesh s₁ w₀) ?_
  filter_upwards [stepSize_zero.eventually
    (gt_mem_nhds (by positivity : 0 < interval E m⁻¹ (B^m) κ R n/4))] with i h
  exact discrete_oscillation hd hc hw hr (stepSize_pos i) ha
    (hf.pressure_track hb (stepSize_pos i)) ht h.le (hf.fields hb (stepSize_pos i))
    (in_window hs h.le) (in_window hs' h.le)

#print axioms oscillation
end Flow

end

/-! ## Fixed universal constants for every positive-time strip -/

section
open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

omit [BorelSpace E] [Nontrivial E] in
theorem short_plan (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hK : 0 < K)
    (hpq : PowerPair p q) (hB : 0 < B) (hM : 0 < M) :
    ∃ κ ε, κ ≤ M ∧ Plan μ c K p q B κ ε := by
  have he := expense_pos μ hc hK
  let κ := min M (B/2/expense μ c K)
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨ε,h⟩ := plan_for μ hc hK hpq hB hk ((le_div_iff₀ he).mp (min_le_right _ _))
  exact ⟨κ,ε,min_le_left _ _,h⟩

structure Constants (μ : Measure E) (c m : ℝ) where
  K : ℝ
  κ : ℝ
  q : ℝ
  ε : ℝ
  δ : ℝ
  α : ℝ
  power : 0 < m
  windows : Cutoffs μ c K
  plan : Plan μ c K m⁻¹ q (leftMass μ m⁻¹) κ ε
  reduce : Reduction μ q ε δ
  exponent : α ∈ Ioo (0:ℝ) 1
  decay : 1-δ ≤ fraction E m⁻¹ ^ α

theorem constants (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hm : 0 < m) :
    Nonempty (Constants μ c m) := by
  obtain ⟨K,hK,hW⟩ := cutoffs μ c
  have hp := inv_pos.mpr hm
  obtain ⟨κ,ε,_,hP⟩ := short_plan μ hc hK (pair hp) (leftMass_pos μ hp) one_pos
  obtain ⟨δ,hD⟩ := reduction μ (max 1 (m⁻¹)⁻¹) hP.gain
  obtain ⟨α,ha,h⟩ := select_exponent (fraction_pos E m⁻¹) hD.shrink.2
  exact ⟨⟨K,κ,_,ε,δ,α,hm,hW,hP,hD,ha,h⟩⟩

namespace Constants
variable (U₀ : Constants μ c m)

def rate := U₀.α * min m⁻¹ 1

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem rate_mem : U₀.rate ∈ Ioo (0:ℝ) 1 :=
  exponent_mem (inv_pos.mpr U₀.power) U₀.exponent

def lengthScale (A t : ℝ) := (t / (U₀.κ*A^(m⁻¹-1)))^((orderAt E)⁻¹)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem length_pos (hA : 0 < A) (ht : 0 < t) : 0 < U₀.lengthScale A t := by
  have := U₀.plan.length
  unfold lengthScale
  positivity

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem length_exact (hA : 0 < A) (ht : 0 < t) :
    span E m⁻¹ A U₀.κ (U₀.lengthScale A t) = t := by
  have := U₀.plan.length
  unfold span lengthScale
  rw [Real.rpow_inv_rpow (by positivity) (order_mem E).1.ne']
  exact mul_div_cancel₀ _ (mul_pos U₀.plan.length (Real.rpow_pos_of_pos hA _)).ne'

end Constants

end

/-! ## Space-time neighborhoods inside the intrinsic cylinders -/

section
open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

variable (Z : Constants μ c m) {v₀ v₁ : E → ℝ}

def separation (s₀ s₁ : ℝ≥0) (x y : E) := max |(s₀:ℝ)-s₁| (dist x y)

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem separation_eq (s₀ s₁ : ℝ≥0) (x y : E) :
    separation s₀ s₁ x y = dist (s₀,x) (s₁,y) := by
  rw [Prod.dist_eq]
  rfl

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem separation_nn (s₀ s₁ : ℝ≥0) (x y : E) : 0 ≤ separation s₀ s₁ x y :=
  (abs_nonneg _).trans (le_max_left _ _)

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem separation_zero (hd : separation s₀ s₁ x y = 0) : s₀ = s₁ ∧ x = y := by
  rw [separation_eq,dist_eq_zero,Prod.mk.injEq] at hd
  exact hd

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem nearby (hp : 0 < p) (hr : 0 < R) (ht : span E p A κ R = t)
    (hd : separation s₀ s₁ x y ≤ fraction E p ^ n * min (R/2) (t/2)) :
    let T := max (s₀:ℝ) (s₁:ℝ)
    (s₀:ℝ) ∈ Icc (T-interval E p A κ R n/2) T ∧
    (s₁:ℝ) ∈ Icc (T-interval E p A κ R n/2) T ∧ y ∈ ball x (radius E R n) := by
  have h₀ := pow_pos (fraction_pos E p) n
  have h₁ := (le_max_left _ _).trans hd
  have h₂ := (le_max_right _ _).trans hd
  have h₃ : |(s₀:ℝ)-s₁| ≤ interval E p A κ R n/2 := by
    rw [interval,ht,mul_div_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) h₀.le)
  refine ⟨⟨?_,le_max_left _ _⟩,⟨?_,le_max_right _ _⟩,?_⟩
  · rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_right ((abs_nonneg _).trans h₃))
      (by linarith only [(abs_le.mp h₃).1])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith only [(abs_le.mp h₃).2])
      (le_add_of_nonneg_right ((abs_nonneg _).trans h₃))
  rw [mem_ball,dist_comm,radius]
  refine (h₂.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) h₀.le)).trans_lt ?_
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (half_lt_self hr) h₀)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fraction_pos E p).le
      (fraction_shrink E hp) n) hr.le)

end

/-! ## Hölder estimates on the whole positive-time strip for bounded data -/

section
open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

variable (Z : Constants μ c m) {v₀ v₁ : E → ℝ}

variable {P₀ : ℝ≥0 → E → ℝ}
  (hP : ∀ s : ℝ≥0, Realized μ (field m (F s w₀).val) (P₀ s))

namespace Flow
include hf hb hP

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem range (s : ℝ≥0) (x : E) : P₀ s x ∈ Icc (0:ℝ) (B^m) :=
  (hP s).range x (field_range hf.power (hf.bounds hb s).1 (hf.bounds hb s).2)

theorem pressure_holder (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ s₀ s₁ : ℝ≥0, t ≤ (s₀:ℝ) → t ≤ (s₁:ℝ) → ∀ x y : E,
      dist (P₀ s₀ x) (P₀ s₁ y) ≤ C * separation s₀ s₁ x y ^ Z.α := by
  let A := B^m
  have ha := Real.rpow_pos_of_pos hb.pos m
  have hp := inv_pos.mpr hf.power
  let R := Z.lengthScale A t
  have hr : 0 < R := Z.length_pos ha ht
  have he : span E m⁻¹ A Z.κ R = t := Z.length_exact ha ht
  have hξ := fraction_pos E m⁻¹
  have hξ' : fraction E m⁻¹ < 1 := (fraction_le E hp).trans_lt (by norm_num)
  let L := min (R/2) (t/2)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨A/(fraction E m⁻¹*L)^Z.α,div_pos ha (Real.rpow_pos_of_pos (mul_pos hξ hl) _),?_⟩
  intro s₀ s₁ hs₀ _ x y
  apply geometric_bound ⟨hξ,hξ'⟩ Z.reduce.shrink.1.le Z.exponent.1 Z.decay hl ha
    (separation_nn s₀ s₁ x y)
  · intro hd
    obtain ⟨rfl,rfl⟩ := separation_zero hd
    exact dist_self _
  · have hx := hf.range hb hP s₀ x
    have hy := hf.range hb hP s₁ y
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  intro n hd
  obtain ⟨h₀,h₁,h₂⟩ := nearby hp hr he hd
  have h₃ : span E m⁻¹ A Z.κ R ≤ max (s₀:ℝ) (s₁:ℝ) :=
    he.trans_le (hs₀.trans (le_max_left _ _))
  exact (hf.oscillation hb Z.reduce Z.plan Z.windows hr h₃ h₀ h₁).points
    (hP s₀) (hP s₁) (mem_ball_self (radius_pos E hr n)) h₂

theorem holder (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ s₀ s₁ : ℝ≥0, t ≤ (s₀:ℝ) → t ≤ (s₁:ℝ) → ∀ x y : E,
      dist ((P₀ s₀ x)^m⁻¹) ((P₀ s₁ y)^m⁻¹) ≤ C * separation s₀ s₁ x y ^ Z.rate := by
  obtain ⟨C,hC,h⟩ := hf.pressure_holder hb Z hP ht
  have hA := Real.rpow_pos_of_pos hb.pos m
  have hp := inv_pos.mpr hf.power
  refine ⟨_,inverseRate_pos hp hC hA,?_⟩
  exact fun s₀ s₁ h₀ h₁ x y => inverse_bound hp hC hA (hf.range hb hP _ _)
    (hf.range hb hP _ _) (separation_nn _ _ _ _) (h s₀ s₁ h₀ h₁ x y)

#print axioms holder
end Flow

end

end NonLocalLib.Application.E6Fifth
