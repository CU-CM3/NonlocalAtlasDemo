module

public import NonLocalLib.Application.E7FifthFatou43
public import NonLocalLib.Application.E7FifthOrbit41
public import NonLocalLib.Application.E7TailEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Velocity estimates and the fractional energy multiplier
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def chargeSpeed (l α c : ℝ) (V : E → E) (u : E → ℝ) (M : ℝ) (y : E) :=
  l * (gain 2 α y * (∫ x, ‖V x‖^2) + spread V u y) +
    (c^2/l) * ((jumpCost α u y + jumpCost α u (-y)) +
      gain (2*α) (2*α-2) y * (2*M))

omit [Nontrivial E] in
theorem charge_at (hl : 0 < l) (hc : 0 < c) (h : Raw L M u) (hv : Continuous V)
    (hg : HasCompactSupport V) (hb : BondEnergy α u) (k : ℝ) :
    action α c k u 0 V ≤ᵐ[volume] chargeSpeed l α c V u M := by
  have hs : Integrable (fun x => ‖V x‖^2) :=
    (hv.norm.pow 2).integrable_of_hasCompactSupport (compact_square hg)
  have hj : ∀ᵐ y ∂volume, Integrable (jumpSquare α u y) := Integrable.prod_right_ae hb
  have hn : MeasurePreserving (fun y : E => -y) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  filter_upwards [hj,hn.quasiMeasurePreserving.ae hj] with y hy hy'
  have h₁ : Integrable (fun x => |u (x+y)|+|u (x-y)|) := (h.int.abs.comp_add_right y).add (h.int.abs.comp_sub_right y)
  have h₂ : Integrable (loadPair V u y) :=
    cut_pair (hv.norm.pow 2) (compact_square hg) h₁
  have hw := hs.const_mul (gain 2 α y)
  have hp := h₁.const_mul (gain (2*α) (2*α-2) y)
  have h₃ : Integrable (fun x => jumpSquare α u y x + jumpSquare α u (-y) x) := hy.add hy'
  have hm : Integrable (major l α c V u y) :=
    ((hw.add h₂).const_mul l).add ((h₃.add hp).const_mul _)
  unfold action
  rw [← integral_const_mul]
  apply (integral_mono ((interaction_zero h.int hv hg c k y).const_mul _) hm
    (major_at hl hc α V u y)).trans
  unfold major chargeSpeed
  erw [integral_add ((hw.add h₂).const_mul l) ((h₃.add hp).const_mul _),
    integral_const_mul,integral_const_mul,integral_add hw h₂,integral_add h₃ hp,
    integral_add hy hy',integral_const_mul (gain 2 α y),integral_const_mul (gain (2*α) (2*α-2) y),
    integral_add (h.int.abs.comp_add_right y) (h.int.abs.comp_sub_right y),
    integral_add_right_eq_self (fun z => |u z|),integral_sub_right_eq_self (fun z => |u z|)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [h.abs_mass])
      (gain_pos _ _ y))) (by positivity))

#print axioms charge_at

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def subcritical (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) : Prop :=
  s ∈ Ioo (0:ℝ) 1 ∧ 2*s < (finrank ℝ E : ℝ)

theorem subcritical.weights (hs : subcritical E s) :
    Integrable (gain 2 (order E s) : E → ℝ) ∧
    Integrable (gain (2*order E s) (2*order E s-2) : E → ℝ) := by
  have h₀ := hs.1.1
  have h₁ := hs.1.2
  have h₂ := hs.2
  constructor
  · apply gain_int <;> unfold order <;> linarith
  · apply gain_int <;> unfold order <;> linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem zero_probe : Probe (0 : E → ℝ) 0 := by
  refine ⟨⟨continuous_const,continuous_const,?_⟩,HasCompactSupport.zero,HasCompactSupport.zero⟩
  intro x y
  simp only [HasLineDerivAt,Pi.zero_apply,inner_zero_left]
  exact hasDerivAt_const _ _

omit [Nontrivial E] in
theorem Pressure.test (hp : Pressure s c k u Z) (hv : Continuous V) (hg : HasCompactSupport V) :
    InLimit (action (order E s) c k u 0 V) (∫ x, ⟪V x,Z x⟫) := by
  simpa only [Pi.zero_apply,sub_zero] using hp _ _ V zero_probe hv hg

#print axioms subcritical.weights
#print axioms zero_probe
#print axioms Pressure.test

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def leverage (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (α M : ℝ) :=
  1 / (2*(1+(∫ y : E, gain 2 α y)+2*M))

def speedBudget (α c M : ℝ) (u : E → ℝ) :=
  c^2 / leverage E α M * (2*jumpTotal α u + (∫ y : E, gain (2*α) (2*α-2) y) * (2*M))

omit [Nontrivial E] in
theorem leverage_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (α : ℝ) (hM : 0 ≤ M) :
    0 < leverage E α M := by
  have hi : 0 ≤ ∫ y : E, gain 2 α y := integral_nonneg (gain_pos _ _)
  unfold leverage
  positivity

theorem speed_test (hs : subcritical E s) (hc : 0 < c) (hM : 0 ≤ M)
    (hu : Raw L M u) (hw : InLimit (action (order E s) c k u 0 V) (∫ x, ⟪V x,Z x⟫)) (hb : BondEnergy (order E s) u)
    (hv : Continuous V) (hg : HasCompactSupport V) :
    (∫ x, ⟪V x,Z x⟫) ≤ (∫ x, ‖V x‖^2) / 2 + speedBudget (order E s) c M u := by
  let α := order E s
  let l := leverage E α M
  have hl : 0 < l := leverage_pos E α hM
  have hr : 0 ≤ c^2/l := by positivity
  obtain ⟨hi,ho⟩ := hs.weights
  obtain ⟨hf,hf'⟩ := spread_total hu hv hg
  let H := ∫ x, ‖V x‖^2
  have hH : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have h₁ : Integrable (fun y => gain 2 α y * H + spread V u y) := (hi.mul_const _).add hf
  have h₂ : Integrable (fun y => jumpCost α u y + jumpCost α u (-y)) :=
    hb.integrable.add hb.integrable.comp_neg
  have h₃ := ho.mul_const (2*M)
  have h₄ : Integrable (fun y => jumpCost α u y + jumpCost α u (-y) +
      gain (2*α) (2*α-2) y * (2*M)) := h₂.add h₃
  have hm : Integrable (chargeSpeed l α c V u M) :=
    (h₁.const_mul _).add (h₄.const_mul _)
  have hn (y : E) : 0 ≤ chargeSpeed l α c V u M y := by
    have ha := gain_pos 2 α y
    have hb' := gain_pos (2*α) (2*α-2) y
    have hx := jump_nonneg α u y
    have hy := jump_nonneg α u (-y)
    have hf₀ : 0 ≤ spread V u y := integral_nonneg fun _ => by unfold loadPair; positivity
    unfold chargeSpeed
    unfold H at hH
    positivity
  have ht : (∫ x, ⟪V x,Z x⟫) ≤ ∫ y, chargeSpeed l α c V u M y := by
    apply le_of_tendsto' hw.2
    intro n
    exact (integral_mono_ae (hw.1 n) hm.integrableOn
      (ae_restrict_of_ae (charge_at hl hc hu hv hg hb k))).trans
        (setIntegral_le_integral hm (Eventually.of_forall hn))
  apply ht.trans
  unfold chargeSpeed
  rw [integral_add (h₁.const_mul l) (h₄.const_mul (c^2/l)),
    integral_const_mul,integral_const_mul,integral_add (hi.mul_const H) hf,
    integral_add h₂ h₃,integral_add hb.integrable hb.integrable.comp_neg,
    integral_neg_eq_self (jumpCost α u),integral_mul_const H,integral_mul_const (2*M)]
  have hle : l*((∫ y : E, gain 2 α y)*H+H*(2*M)) ≤ H/2 := by
    unfold l leverage
    have hi' : 0 ≤ ∫ y : E, gain 2 α y := integral_nonneg (gain_pos _ _)
    field_simp
    linarith
  unfold speedBudget jumpTotal
  unfold H l α at *
  linarith only [hle,mul_le_mul_of_nonneg_left hf' hl.le]

#print axioms leverage_pos
#print axioms speed_test

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def curtain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    ContDiffBump (0:E) :=
  ⟨(n:ℝ)+1,(n:ℝ)+2,by positivity,by linarith⟩

def clipped (n : ℕ) (Z : E → E) (x : E) := curtain E n x • wash n Z x

omit [Nontrivial E] in
theorem clipped_cont (hz : LocallyIntegrable Z) (n : ℕ) : Continuous (clipped n Z) :=
  (curtain E n).continuous.smul (wash_cont n hz)

omit [Nontrivial E] in
theorem clipped_small (Z : E → E) (n : ℕ) : HasCompactSupport (clipped n Z) :=
  (curtain E n).hasCompactSupport.smul_right

omit [Nontrivial E] in
theorem clipped_ae (hz : LocallyIntegrable Z) :
    ∀ᵐ x ∂volume, Tendsto (fun n => clipped n Z x) atTop (𝓝 (Z x)) := by
  filter_upwards [wash_ae hz] with x hx
  apply hx.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
  have hh : x ∈ closedBall (0:E) (curtain E n).rIn := by
    rw [mem_closedBall,dist_zero_right]
    change ‖x‖ ≤ (n:ℝ)+1
    linarith
  simp only [clipped,(curtain E n).one_of_mem_closedBall hh,one_smul]

omit [Nontrivial E] in
theorem clipped_value (hz : LocallyIntegrable Z) (n : ℕ) :
    (∫ x, ‖clipped n Z x‖^2) ≤ ∫ x, ⟪clipped n Z x,wash n Z x⟫ := by
  have hc := clipped_cont hz n
  have hh := clipped_small Z n
  have hu : HasCompactSupport (fun x => ⟪clipped n Z x,wash n Z x⟫) :=
    limited hh (by intro x hx; simp [hx])
  refine integral_mono ((hc.norm.pow 2).integrable_of_hasCompactSupport (compact_square hh))
    ((hc.inner (wash_cont n hz)).integrable_of_hasCompactSupport hu) ?_
  intro x
  change ‖clipped n Z x‖^2 ≤ ⟪clipped n Z x,wash n Z x⟫
  rw [clipped,norm_smul,Real.norm_of_nonneg (curtain E n).nonneg,mul_pow,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right (curtain E n).nonneg (curtain E n).le_one)
    (sq_nonneg _)

omit [Nontrivial E] in
theorem wash_contraction (hv : Continuous V) (hh : HasCompactSupport V) (n : ℕ) :
    (∫ x, ‖wash n V x‖^2) ≤ ∫ x, ‖V x‖^2 := by
  have hc := wash_cont n (hv.integrable_of_hasCompactSupport hh (μ:=volume)).locallyIntegrable
  have hi := (hv.norm.pow 2).integrable_of_hasCompactSupport (compact_square hh) (μ:=volume)
  have hV := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr hi
  exact (integral_mono ((hc.norm.pow 2).integrable_of_hasCompactSupport
    (compact_square (wash_small n hh))) (wash_integrable n hi) (wash_square hV n)).trans_eq
      (wash_integral n hi)

#print axioms clipped_cont
#print axioms clipped_small
#print axioms clipped_ae
#print axioms clipped_value
#print axioms wash_contraction

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

theorem speed_square (hs : subcritical E s) (hc : 0 < c) (hM : 0 ≤ M)
    (hu : Raw L M u) (hp : Smoothed s c k u Z) (hb : BondEnergy (order E s) u)
    (hz : LocallyIntegrable Z) (hm : Measurable Z) :
    MemLp Z 2 volume ∧
    (∫ x, ‖Z x‖^2) ≤ 2*speedBudget (order E s) c M u := by
  have h₁ (n : ℕ) : Integrable (fun x => ‖clipped n Z x‖^2) :=
    ((clipped_cont hz n).norm.pow 2).integrable_of_hasCompactSupport
      (compact_square (clipped_small _ _))
  have h₂ (n : ℕ) : (∫ x, ‖clipped n Z x‖^2) ≤ 2*speedBudget (order E s) c M u := by
    have hh := clipped_small Z n
    have hv := clipped_cont hz n
    have hw := clipped_value hz n
    rw [wash_dual n hv hh hz hm] at hw
    have hc₀ := wash_cont n (hv.integrable_of_hasCompactSupport hh (μ:=volume)).locallyIntegrable
    have htest := (hp n).test hv hh
    rw [action_move n hu.int hu.meas (f:=0) continuous_const HasCompactSupport.zero hv hh,
      wash_dual n hv hh hz hm,
      show wash n (0 : E → ℝ) = 0 by ext; simp [wash]] at htest
    have h₃ := speed_test hs hc hM hu htest hb hc₀ (wash_small n hh)
    linarith only [hw,h₃,wash_contraction hv hh n]
  have h₃ : ∀ᵐ x ∂volume, Tendsto (fun n => ‖clipped n Z x‖^2) atTop (𝓝 (‖Z x‖^2)) :=
    (clipped_ae hz).mono fun _ hx => hx.norm.pow 2
  obtain ⟨hi,hl⟩ := Entropy.pass_budget h₁ (fun _ _ => sq_nonneg _) (hm.norm.pow_const 2)
    (fun _ => sq_nonneg _) h₃ h₂ tendsto_const_nhds
  exact ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi,hl⟩

#print axioms speed_square

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

structure JumpStrip (α T : ℝ) (U : ℝ → E → ℝ) : Prop where
  finite : ∀ᵐ t ∂during T, BondEnergy α (U t)
  int : Integrable (fun t => jumpTotal α (U t)) (during T)

omit [Nontrivial E] in
theorem total_meas (h : Measurable (Function.uncurry Zw)) : Measurable (total Zw) :=
  (h.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

omit [Nontrivial E] in
theorem JumpStrip.budget (h : JumpStrip α T U) (c M : ℝ) :
    Integrable (fun t => 2*speedBudget α c M (U t)) (during T) :=
  (((h.int.const_mul 2).add (integrable_const _)).const_mul _).const_mul _

theorem strip_speed (hs : subcritical E s) (hc : 0 < c) (hM : 0 ≤ M)
    (hu : ∀ t ∈ Icc 0 T, Raw L M (U t))
    (hp : ∀ᵐ t ∂during T, Smoothed s c k (U t) (Zw t))
    (hb : JumpStrip (order E s) T U)
    (hz : ∀ᵐ t ∂during T, LocallyIntegrable (Zw t)) (hm : Measurable (Function.uncurry Zw)) :
    Squares T Zw := by
  have hh : ∀ᵐ t ∂during T, MemLp (Zw t) 2 volume ∧
      total Zw t ≤ 2*speedBudget (order E s) c M (U t) := by
    filter_upwards [hp,hb.finite,hz,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h₁ h₂ h₃ ht
    exact speed_square hs hc hM (hu t (Ioc_subset_Icc_self ht)) h₁ h₂ h₃
      (hm.comp (measurable_const.prodMk measurable_id))
  refine ⟨hm,hh.mono fun _ ht => ht.1,(hb.budget c M).mono' (total_meas hm).aestronglyMeasurable ?_⟩
  filter_upwards [hh] with t ht
  rw [Real.norm_of_nonneg (show 0 ≤ total Zw t from integral_nonneg fun _ => sq_nonneg _)]
  exact ht.2

#print axioms total_meas
#print axioms JumpStrip.budget
#print axioms strip_speed

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

open E6Continue.Spectral

/-- The Fourier convention of the first energy: the square of
∇H has the multiplier (2π|ξ|)^(2−2s). -/
structure HalfStrip (s T : ℝ) (U : ℝ → E → ℝ) (W : ℝ → Waves E) : Prop where
  repr : ∀ᵐ t ∂during T, ⇑(W t) =ᵐ[volume] complexify (U t)
  finite : ∀ᵐ t ∂during T, Integrable (fractional (2-2*s) (W t))
  int : Integrable (fun t => Dissipation.gradient s (W t)) (during T)

theorem HalfStrip.jumps {w : ℝ → Waves E} (h : HalfStrip s T U w)
    (hs : subcritical E s) (hu : Measurable (Function.uncurry U)) :
    JumpStrip (order E s) T U := by
  have h₀ : Orders E s := ⟨hs.1.1,hs.1.2,hs.2⟩
  have h₁ : ∀ᵐ t ∂during T, BondEnergy (order E s) (U t) ∧
      (coefficient E (2-2*s))⁻¹ * Dissipation.gradient s (w t) = jumpTotal (order E s) (U t) := by
    filter_upwards [h.repr,h.finite] with t hv hi
    obtain ⟨hb,he⟩ := calibrated_jump (u:=U t) h₀.power (exponents (E:=E) (s:=s))
      (hu.comp (measurable_const.prodMk measurable_id)) hv hi
    have ht := bond_of_double hb
    have hr : order E s = Dissipation.order E s + 2 := by unfold order Dissipation.order; ring
    rw [hr,ht.2,Dissipation.gradient,← he,inv_mul_cancel_left₀ (coefficient_pos h₀.power).ne']
    exact ⟨ht.1,rfl⟩
  exact ⟨h₁.mono fun _ ht => ht.1,(h.int.const_mul _).congr (h₁.mono fun _ ht => ht.2)⟩

#print axioms HalfStrip.jumps

end NonLocalLib.Application.E7Fifth.Viscous
