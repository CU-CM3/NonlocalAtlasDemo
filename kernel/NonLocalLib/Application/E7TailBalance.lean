module

public import NonLocalLib.Application.E7TailSpatial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The local balance including the pressure and product defect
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

variable {G V Z J : E → E} {f p : E → ℝ}

def ridge (μ B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  stroke μ η (plane B e x) (over B η e u x)

def thrust (B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  push (plane B e x) (over B η e u x) • e

def grade (μ B η : ℝ) (e : E) (u : E → ℝ) (G : E → E) (x : E) :=
  (u x+μ) • tangent B η e u G x + thrust B η e u x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem limited {Y D : Type*} [Zero Y] [Zero D] {p : E → D} {f : E → Y}
    (h : HasCompactSupport p) (hh : ∀ x, p x = 0 → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact h
    (fun x hx => subset_closure (show x ∈ Function.support p from fun eq => hx (hh x eq)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem ridge_line (h : SlopeField u G) (μ B η : ℝ) (e x y : E) :
    HasLineDerivAt ℝ (ridge μ B η e u) ⟪grade μ B η e u G x,y⟫ x y := by
  have hp := plane_line B e x y
  have hw := (weight_field h B η e).line x y
  unfold HasLineDerivAt at hp hw ⊢
  have h₃ := (cube_over _).comp (0:ℝ) (over_line h B η e x y)
  have h₃' : HasDerivAt (fun t : ℝ => over B η e u (x+t • y) ^ 3)
      (3 * over B η e u x ^ 2 * ⟪slope B e G x,y⟫) 0 := by
    rw [zero_smul,add_zero] at h₃
    exact h₃
  have ht := (((hp.add_const η).add_const μ).mul hw).add (h₃'.const_mul (2/3))
  have heq : ridge μ B η e u = fun z =>
      (plane B e z+η+μ)*weight B η e u z + 2/3*over B η e u z^3 := by
    funext z; unfold ridge stroke weight; ring
  rw [heq]
  rw [zero_smul,add_zero] at ht
  convert ht using 1
  rw [grade,inner_add_left,real_inner_smul_left,thrust,real_inner_smul_left,
    tangent,real_inner_smul_left,push,weight]
  by_cases hv : over B η e u x = 0
  · simp [hv]
  have hh := excess_live (rfl : over B η e u x = _) hv
  linarith only [congrArg (fun m : ℝ => m * (2*over B η e u x) * ⟪slope B e G x,y⟫) hh]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem ridge_test (h : SlopeField u G) (ht : Tendsto u (cocompact E) (𝓝 0))
    (hB : 0 < B) (he : 0 < η) (e : E) (μ : ℝ) :
    Probe (ridge μ B η e u) (grade μ B η e u G) ∧
      Continuous (thrust B η e u) ∧ HasCompactSupport (thrust B η e u) := by
  have ho := over_cont h.cont B η e
  have hc := over_compact ht hB he e
  have hu := h.cont
  have hv := (weight_field h B η e).grad
  have hT : Continuous (thrust B η e u) := by unfold thrust push plane; fun_prop
  refine ⟨⟨⟨?_,?_,ridge_line h μ B η e⟩,limited hc ?_,limited hc ?_⟩,hT,limited hc ?_⟩
  · unfold ridge stroke plane; fun_prop
  · unfold grade; fun_prop
  · intro x hx; simp [ridge,stroke,hx]
  · intro x hx; simp [grade,tangent,thrust,push,hx]
  · intro x hx; simp [thrust,push,hx]

#print axioms limited
#print axioms ridge_line
#print axioms ridge_test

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

variable {G V Z J : E → E} {f p : E → ℝ}

omit [Nontrivial E] in
theorem Probe.mul_int (h : Probe f G) (hp : Continuous p) :
    Integrable (fun x => f x * p x) :=
  (h.cont.mul hp).integrable_of_hasCompactSupport
    (limited h.small (by intro x hx; simp [hx]))

omit [Nontrivial E] in
theorem Probe.dot_int (h : Probe f G) (hp : Continuous V) :
    Integrable (fun x => ⟪G x,V x⟫) :=
  (h.grad.inner hp).integrable_of_hasCompactSupport
    (limited h.localG (by intro x hx; simp [hx]))

omit [Nontrivial E] in
theorem Probe.pairing (h : Probe f G) (e : E) (hp : Continuous p)
    (hz : Continuous (fun x => ⟪V x,e⟫))
    (hd : ∀ x, HasLineDerivAt ℝ p ⟪V x,e⟫ x e) :
    (∫ x, f x * ⟪V x,e⟫) = -(∫ x, ⟪G x,e⟫ * p x) := by
  have hi : Integrable (fun x => ⟪G x,e⟫ * p x) :=
    ((h.grad.inner continuous_const).mul hp).integrable_of_hasCompactSupport
      (limited h.localG (by intro x hx; simp [hx]))
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℝ) (v:=e) (f:=f) (f':=fun x => ⟪G x,e⟫)
    (g:=p) (g':=fun x => ⟪V x,e⟫) hi (h.mul_int hz) (h.mul_int hp)
    (fun x _ => h.line x e) (fun x _ => hd x)

omit [Nontrivial E] in
theorem Probe.plane_work (h : Probe f G) (B : ℝ) (e : E) :
    (∫ x, ⟪G x,plane B e x • e⟫) = -‖e‖^2 * ∫ x, f x * plane B e x := by
  have hp : Continuous (plane B e) := by unfold plane; fun_prop
  have ht := h.pairing (V:=fun x => plane B e x • e) e hp
    (by fun_prop) (by
      intro x; rw [real_inner_smul_left]; exact plane_line B e x e)
  simp_rw [real_inner_smul_left,real_inner_self_eq_norm_sq,← mul_assoc] at ht
  rw [integral_mul_const] at ht
  simp_rw [real_inner_smul_right,mul_comm (plane B e _) (⟪_,e⟫)]
  linarith only [ht]

#print axioms Probe.mul_int
#print axioms Probe.dot_int
#print axioms Probe.pairing
#print axioms Probe.plane_work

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

variable {G V Z J : E → E} {f p : E → ℝ}

def interaction (c k : ℝ) (u f : E → ℝ) (V : E → E) (y x : E) :=
  k * f x * (u (x+y) + u (x-y) - 2*u x) + c * ⟪V x,y⟫ * (u (x+y) - u (x-y))

def action (α c k : ℝ) (u f : E → ℝ) (V : E → E) (y : E) :=
  radial α y * ∫ x, interaction c k u f V y x

/-- Test the Riesz velocity with V and its divergence with f. Both
parts use symmetric truncations; c and k include the factor 1/2. -/
def Pressure (s c k : ℝ) (u : E → ℝ) (Z : E → E) : Prop :=
  ∀ f G V, Probe f G → Continuous V → HasCompactSupport V →
    InLimit (action (order E s) c k u f V)
      (∫ x, ⟪V x - G x,Z x⟫)

def paid (μ B η : ℝ) (e : E) (u : E → ℝ) (G Z : E → E) (x : E) :=
  -⟪tangent B η e u G x,(u x+μ) • Z x⟫

omit [Nontrivial E] in
theorem Pressure.turns (hp : Pressure s c k u Z)
    (hu : SlopeField u G) (ht : Tendsto u (cocompact E) (𝓝 0))
    (hB : 0 < B) (hη : 0 < η) (e : E) (μ : ℝ) :
    InLimit (fee (order E s) c k μ η B e u) (∫ x, paid μ B η e u G Z x) := by
  obtain ⟨ht₁,ht₂,ht₃⟩ := ridge_test hu ht hB hη e μ
  have hv := hp _ _ _ ht₁ ht₂ ht₃
  have heq : action (order E s) c k u (ridge μ B η e u) (thrust B η e u) =
      fee (order E s) c k μ η B e u := by
    funext y
    unfold action fee
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    rw [interaction,thrust,real_inner_smul_left,ridge,bond]
    unfold Viscous.turns
    ring
  rw [heq] at hv
  convert hv using 1
  symm
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [paid,grade,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem work_estimate (hu : Slice L M u) (hf : SlopeField u G)
    (hz : Pressure s c k u Z) (hB : 0 < B) (hη : 0 < η) (hm : μ ∈ Icc 0 η)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (he : ‖e‖ ≤ a) (hC : Rate E s c k a L M C) :
    (∫ x, paid μ B η e u G Z x) ≤ (C-a^2) * (∫ x, amount B η e u x) :=
  pressure_work hu hB hη hm hs hc hk ha he hC (hz.turns hf hu.zero hB hη _ _)

#print axioms Pressure.turns
#print axioms work_estimate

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

variable {G V Z J : E → E} {f p : E → ℝ}

def mix (δ μ : ℝ) (G Z J : E → E) (x : E) :=
  δ • G x + J x + μ • Z x

def error (u : E → ℝ) (Z J : E → E) (x : E) :=
  J x - u x • Z x

/-- Spatial weak equation after a convolution. Z is the averaged
pressure gradient; J averages the product of u with that gradient. -/
def Balance (δ μ : ℝ) (G Z J : E → E) (p : E → ℝ) : Prop :=
  ∀ f V, Probe f V → (∫ x, f x * p x) = -(∫ x, ⟪V x,mix δ μ G Z J x⟫)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem absorb (hd : 0 < δ) (hv : v ∈ Icc 0 L) (y z : E) :
    -(2*v)*⟪y,δ • y + z⟫ ≤ L/δ*‖z‖^2 := by
  have hp : 0 ≤ (δ*‖y‖-‖z‖)^2 := sq_nonneg _
  have h' := (neg_le_abs _).trans (abs_real_inner_le_norm y z)
  have he : -2*⟪y,δ • y + z⟫ ≤ ‖z‖^2/δ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,le_div_iff₀ hd]
    linarith only [hp,mul_le_mul_of_nonneg_left h' hd.le,sq_nonneg (δ*‖y‖)]
  calc
    _ = v*(-2*⟪y,δ • y + z⟫) := by ring
    _ ≤ L*(‖z‖^2/δ) := le_trans (mul_le_mul_of_nonneg_left he hv.1)
      (mul_le_mul_of_nonneg_right hv.2 (by positivity))
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem decomposition (δ μ : ℝ) (G Z J : E → E) (u : E → ℝ)
    (x e : E) (B : ℝ) :
    mix δ μ G Z J x =
      δ • slope B e G x + error u Z J x + δ • (plane B e x • e) + (u x+μ) • Z x := by
  unfold mix error slope
  rw [smul_sub,add_smul]
  abel

#print axioms absorb
#print axioms decomposition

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

variable {G V Z J : E → E} {f p : E → ℝ}

omit [Nontrivial E] in
theorem at_work (hu : Slice L M u) (hd : 0 < δ) (hB : 0 < B) (he : 0 < η)
    (μ : ℝ) (G Z J : E → E) (e x : E) :
    -⟪tangent B η e u G x,mix δ μ G Z J x⟫ ≤
      L/δ * ‖error u Z J x‖^2 +
        (-δ) * ⟪tangent B η e u G x,plane B e x • e⟫ + paid μ B η e u G Z x := by
  have hv : over B η e u x ∈ Icc 0 L :=
    let h := excess_mem (hu.bounds x).1 (plane_pos hB e x).le he.le
    ⟨h.1,h.2.trans (hu.bounds x).2⟩
  rw [decomposition δ μ G Z J u x e B,inner_add_right,inner_add_right,
    real_inner_smul_right _ _ δ,paid]
  have ht := absorb hd hv (slope B e G x) (error u Z J x)
  unfold tangent
  simp only [real_inner_smul_left]
  linarith only [ht]

omit [Nontrivial E] in
theorem tested (hu : Slice L M u) (hf : SlopeField u G) (hz : Continuous Z)
    (hj : Continuous J) (hb : Balance δ μ G Z J p) (hd : 0 < δ)
    (hi : Integrable (fun x => ‖error u Z J x‖^2))
    (hB : 0 < B) (he : 0 < η) (e : E) :
    (∫ x, weight B η e u x * p x) ≤
      L/δ * (∫ x, ‖error u Z J x‖^2) +
        δ*‖e‖^2 * (∫ x, weight B η e u x * plane B e x) +
        (∫ x, paid μ B η e u G Z x) := by
  have ht := weight_test hf hu.zero hB he e
  have hg := hf.grad
  have hw := hf.cont
  have h₁ := hi.const_mul (L/δ)
  have h₂ := (ht.dot_int (V:=fun x => plane B e x • e)
    (by unfold plane; fun_prop)).const_mul (-δ)
  have h₃ : Integrable (paid μ B η e u G Z) :=
    (ht.dot_int (V:=fun x => (u x+μ) • Z x) (by fun_prop)).neg
  have h₄ := (ht.dot_int (V:=mix δ μ G Z J) (by unfold mix; fun_prop)).neg
  rw [hb _ _ ht,← integral_neg]
  apply (integral_mono h₄ ((h₁.add h₂).add h₃) (at_work hu hd hB he μ G Z J e)).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (show Integrable (fun x => L/δ * ‖error u Z J x‖^2 + (-δ) * ⟪tangent B η e u G x,plane B e x • e⟫) volume from h₁.add h₂) h₃,integral_add h₁ h₂,integral_const_mul,
    integral_const_mul,ht.plane_work]
  ring

#print axioms at_work
#print axioms tested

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

variable {G V Z J : E → E} {f p : E → ℝ}

/-- Slice of the weak equation averaged in space. -/
structure Frame (s c k L M δ μ : ℝ) (u p : E → ℝ) (G Z J : E → E) : Prop where
  slice : Slice L M u
  field : SlopeField u G
  time : Continuous p
  grad : Continuous Z
  flux : Continuous J
  balance : Balance δ μ G Z J p
  pressure : Pressure s c k u Z

omit [Nontrivial E] in
theorem local_work (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : ‖e‖ ≤ a) :
    δ*‖e‖^2 * (∫ x, weight B η e u x * plane B e x) ≤
      a^2 * (∫ x, amount B η e u x) := by
  have hb : δ*‖e‖^2 ≤ a^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hd.2).trans
      (pow_le_pow_left₀ (norm_nonneg _) he 2)
  have hg : Integrable (fun x => weight B η e u x * plane B e x) := by
    apply hu.test hB hη e
    · have := over_cont hu.cont B η e
      unfold weight plane
      fun_prop
    · intro x hx; simp [weight,hx]
  have hl : ∀ x, weight B η e u x * plane B e x ≤ amount B η e u x := by
    intro x
    by_cases h : over B η e u x = 0
    · simp [weight,h,amount]
    have hh := excess_live (rfl : over B η e u x = _) h
    have hn : 0 ≤ over B η e u x := le_max_right _ _
    rw [weight,amount,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh,hn,hη]) (sq_nonneg _)
  exact mul_le_mul hb (integral_mono hg (hu.work hB hη e) hl)
    (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (plane_pos hB e x).le)
    (sq_nonneg _)

theorem Frame.weighted (h : Frame s c k L M δ μ u p G Z J)
    (hd : δ ∈ Ioc (0:ℝ) 1) (hi : Integrable (fun x => ‖error u Z J x‖^2))
    (hB : 0 < B) (hη : 0 < η) (hm : μ ∈ Icc 0 η)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (he : ‖e‖ ≤ a) (hC : Rate E s c k a L M C) :
    (∫ x, weight B η e u x * (p x - C*u x)) ≤
      L/δ * (∫ x, ‖error u Z J x‖^2) := by
  have hv := tested h.slice h.field h.grad h.flux h.balance hd.1 hi hB hη e
  have h₁ := local_work h.slice hB hη hd he
  have h₂ := work_estimate h.slice h.field h.pressure hB hη hm hs hc hk ha he hC
  have ht := weight_test h.field h.slice.zero hB hη e
  have heq : (fun x => weight B η e u x * (p x - C*u x)) = fun x =>
      weight B η e u x * p x - C * amount B η e u x := by
    funext x; unfold amount weight; ring
  have hw : Integrable (amount B η e u) := h.slice.work hB hη e
  rw [heq,integral_sub (ht.mul_int h.time) (hw.const_mul C),integral_const_mul]
  linarith only [hv,h₁,h₂]

#print axioms local_work
#print axioms Frame.weighted

end NonLocalLib.Application.E7Fifth.Viscous
