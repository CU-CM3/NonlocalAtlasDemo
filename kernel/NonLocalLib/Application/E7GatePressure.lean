module

public import NonLocalLib.Application.E7GateRates
public import NonLocalLib.Application.E7TailBalance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Testing the pressure against a truncated excess

Use the pressure and its divergence in the weak equation. The auxiliary
gradient is added and subtracted in the same flux. All estimates use
only first derivatives of the moving quadratic ramp.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {G Z J : E → E} {p f : E → ℝ}
def rampGrad (L B : ℝ) (e : E) (G : E → E) (x : E) := G x - rise L B e x • e
def gapSq (L B η : ℝ) (e : E) (u : E → ℝ) (x : E) := gap L B η e u x ^ 2
def gapGrad (L B η : ℝ) (e : E) (u : E → ℝ) (G : E → E) (x : E) :=
  (2*gap L B η e u x) • rampGrad L B e G x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem wall_line (L B : ℝ) (e x y : E) :
    HasLineDerivAt ℝ (wall L B e) (rise L B e x * ⟪e,y⟫) x y := by
  unfold HasLineDerivAt
  simp only [wall,level_shift,real_inner_smul_right]
  have hd : HasDerivAt (fun t : ℝ => level B e x+t*⟪e,y⟫) ⟪e,y⟫ (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ⟪e,y⟫).const_add (level B e x))
  have h := ((square_over _).comp (0:ℝ) hd).const_mul L
  simp only [zero_mul,add_zero] at h
  rw [rise,speed]
  convert h using 1 <;> first | rfl | (unfold ramp; ring)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem gap_line (h : SlopeField u G) (L B η : ℝ) (e x y : E) :
    HasDerivAt (fun t : ℝ => u (x+t • y) - (wall L B e (x+t • y) + η))
      ⟪rampGrad L B e G x,y⟫ 0 := by
  have hp := wall_line L B e x y
  have hu := h.line x y
  unfold HasLineDerivAt at hp hu
  rw [rampGrad,inner_sub_left,real_inner_smul_left]
  exact hu.sub (hp.add_const η)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem gap_field (h : SlopeField u G) (L B η : ℝ) (e : E) :
    SlopeField (gapSq L B η e u) (gapGrad L B η e u G) := by
  have ho := gap_cont h.cont L B η e
  refine ⟨ho.pow 2,?_,?_⟩
  · have hg := h.grad
    unfold gapGrad rampGrad rise speed ramp level
    fun_prop
  intro x y
  rw [gapGrad,real_inner_smul_left]
  have hh := (square_over _).comp (0:ℝ) (gap_line h L B η e x y)
  rw [zero_smul,add_zero] at hh
  exact hh

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem gap_test (h : SlopeField u G) (ht : Tendsto u (cocompact E) (𝓝 0))
    (hL : 0 < L) (he : 0 < η) (B : ℝ) (e : E) :
    Probe (gapSq L B η e u) (gapGrad L B η e u G) := by
  have hc := gap_compact ht hL he B e
  refine ⟨gap_field h L B η e,limited hc ?_,limited hc ?_⟩
  · intro x hx; simp [gapSq,hx]
  intro x hx; simp [gapGrad,hx]

#print axioms wall_line
#print axioms gap_line
#print axioms gap_field
#print axioms gap_test

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {G Z J : E → E} {p f : E → ℝ}

def track (L B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  stroke 0 η (wall L B e x) (gap L B η e u x)
def thrustAt (L B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  (rise L B e x * gap L B η e u x ^ 2) • e
def trackGrad (L B η : ℝ) (e : E) (u : E → ℝ) (G : E → E) (x : E) :=
  u x • gapGrad L B η e u G x + thrustAt L B η e u x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem track_line (h : SlopeField u G) (L B η : ℝ) (e x y : E) :
    HasLineDerivAt ℝ (track L B η e u) ⟪trackGrad L B η e u G x,y⟫ x y := by
  have hp := wall_line L B e x y
  have hw := (gap_field h L B η e).line x y
  unfold HasLineDerivAt at hp hw ⊢
  have h₃ := (cube_over _).comp (0:ℝ) (gap_line h L B η e x y)
  have h₃' : HasDerivAt (fun t : ℝ => gap L B η e u (x+t • y) ^ 3)
      (3 * gap L B η e u x ^ 2 * ⟪rampGrad L B e G x,y⟫) 0 := by
    rw [zero_smul,add_zero] at h₃
    exact h₃
  have ht := ((hp.add_const η).mul hw).add (h₃'.const_mul (2/3))
  have heq : track L B η e u = fun z =>
      (wall L B e z+η)*gapSq L B η e u z + 2/3*gap L B η e u z^3 := by
    funext z; unfold track stroke gapSq; ring
  rw [heq]
  rw [zero_smul,add_zero] at ht
  convert ht using 1
  rw [trackGrad,inner_add_left,real_inner_smul_left,thrustAt,real_inner_smul_left,
    gapGrad,real_inner_smul_left,gapSq]
  by_cases hv : gap L B η e u x = 0
  · simp [hv]
  have hh := excess_live (rfl : gap L B η e u x = _) hv
  linarith only [congrArg (fun m : ℝ => m * (2*gap L B η e u x) * ⟪rampGrad L B e G x,y⟫) hh]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem track_test (h : SlopeField u G) (ht : Tendsto u (cocompact E) (𝓝 0))
    (hL : 0 < L) (he : 0 < η) (B : ℝ) (e : E) :
    Probe (track L B η e u) (trackGrad L B η e u G) ∧
      Continuous (thrustAt L B η e u) ∧ HasCompactSupport (thrustAt L B η e u) := by
  have ho := gap_cont h.cont L B η e
  have hc := gap_compact ht hL he B e
  have hu := h.cont
  have hv := (gap_field h L B η e).grad
  have hT : Continuous (thrustAt L B η e u) := by unfold thrustAt rise speed ramp level; fun_prop
  refine ⟨⟨⟨?_,?_,track_line h L B η e⟩,limited hc ?_,limited hc ?_⟩,hT,limited hc ?_⟩
  · unfold track stroke wall quad ramp level; fun_prop
  · unfold trackGrad; fun_prop
  · intro x hx; simp [track,stroke,hx]
  · intro x hx; simp [trackGrad,gapGrad,thrustAt,hx]
  · intro x hx; simp [thrustAt,hx]

def workAt (L B η : ℝ) (e : E) (u : E → ℝ) (G Z : E → E) (x : E) :=
  -⟪gapGrad L B η e u G x,u x • Z x⟫

omit [Nontrivial E] in
theorem work_identity (hp : Pressure s c k u Z)
    (hu : SlopeField u G) (ht : Tendsto u (cocompact E) (𝓝 0))
    (hL : 0 < L) (hη : 0 < η) (B : ℝ) (e : E) :
    InLimit (toll (order E s) c k L η B e u) (∫ x, workAt L B η e u G Z x) := by
  obtain ⟨ht₁,ht₂,ht₃⟩ := track_test hu ht hL hη B e
  have hv := hp _ _ _ ht₁ ht₂ ht₃
  have heq : action (order E s) c k u (track L B η e u) (thrustAt L B η e u) =
      toll (order E s) c k L η B e u := by
    funext y
    unfold action toll
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    rw [interaction,thrustAt,real_inner_smul_left,track,fluxPair,turn]
    unfold rise wall
    ring
  rw [heq] at hv
  convert hv using 1
  symm
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [workAt,trackGrad,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

#print axioms track_line
#print axioms track_test
#print axioms work_identity

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {G Z J : E → E} {p f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem split_flux (δ L B : ℝ) (G Z J : E → E) (u : E → ℝ) (x e : E) :
    mix δ 0 G Z J x =
      (δ • rampGrad L B e G x + (error u Z J x + δ • (rise L B e x • e))) +
        u x • Z x := by
  unfold mix error rampGrad
  rw [smul_sub,zero_smul]
  abel

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] in
theorem pair_square (x y : E) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
  linarith only [sq_nonneg (‖x‖-‖y‖)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem rise_cost (ht : quad L t ≤ w) (hL : 0 < L) (he : ‖e‖ ≤ ρ) (δ : ℝ) :
    ‖δ • (speed L t • e)‖^2 ≤ δ^2*(4*L*w*ρ^2) := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_pow,sq_abs,speed_square]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)
  exact mul_nonneg (by positivity) ((quad_nonneg hL.le _).trans ht)

omit [Nontrivial E] in
theorem cost_at (hu : Slice L M u) (hd : 0 < δ) (hL : 0 < L) (hη : 0 < η)
    (he : ‖e‖ ≤ ρ) (G Z J : E → E) (B : ℝ) (x : E) :
    -⟪gapGrad L B η e u G x,mix δ 0 G Z J x⟫ ≤
      2*(L/δ)*‖error u Z J x‖^2 + 8*δ*L^2*ρ^2*u x + workAt L B η e u G Z x := by
  have hv : gap L B η e u x ∈ Icc 0 L :=
    let h := excess_mem (hu.bounds x).1 (quad_nonneg hL.le (level B e x)) hη.le
    ⟨h.1,h.2.trans (hu.bounds x).2⟩
  rw [split_flux δ L B G Z J u x e,inner_add_right,neg_add,workAt]
  apply add_le_add_left
  rw [gapGrad,real_inner_smul_left,← neg_mul]
  by_cases h : gap L B η e u x = 0
  · have hx := (hu.bounds x).1
    rw [h,mul_zero,neg_zero,zero_mul]
    positivity
  have ht := (live_load hL (hu.bounds x) hη.le (v:=gap L B η e u x) (t:=level B e x)
    rfl h).1
  refine (absorb hd hv (rampGrad L B e G x) (error u Z J x + δ • (rise L B e x • e))).trans ?_
  have h₁ := pair_square (error u Z J x) (δ • (rise L B e x • e))
  have h₂ := rise_cost ht hL he δ
  unfold rise at h₁ ⊢
  have h₃ := h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)))
  apply (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ L/δ by positivity)).trans_eq
  field_simp
  ring

#print axioms split_flux
#print axioms pair_square
#print axioms rise_cost
#print axioms cost_at

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {G Z J : E → E} {p f : E → ℝ}

omit [Nontrivial E] in
theorem tested_slice (h : Frame s c k L M δ 0 u p G Z J)
    (hd : 0 < δ) (hi : Integrable (fun x => ‖error u Z J x‖^2))
    (hL : 0 < L) (hη : 0 < η) (B : ℝ) (he : ‖e‖ ≤ ρ) :
    (∫ x, gapSq L B η e u x * p x) ≤
      2*(L/δ) * (∫ x, ‖error u Z J x‖^2) +
        8*δ*L^2*ρ^2*M + (∫ x, workAt L B η e u G Z x) := by
  have ht := gap_test h.field h.slice.zero hL hη B e
  have hg := h.field.grad
  have hw := h.field.cont
  have hz := h.grad
  have hj := h.flux
  have h₁ := hi.const_mul (2*(L/δ))
  have h₂ := h.slice.int.const_mul (8*δ*L^2*ρ^2)
  have h₃ : Integrable (workAt L B η e u G Z) :=
    (ht.dot_int (V:=fun x => u x • Z x) (by fun_prop)).neg
  have h₄ := (ht.dot_int (V:=mix δ 0 G Z J) (by unfold mix; fun_prop)).neg
  rw [h.balance _ _ ht,← integral_neg]
  apply (integral_mono h₄ ((h₁.add h₂).add h₃) (cost_at h.slice hd hL hη he G Z J B)).trans
  simp only [Pi.add_apply]
  rw [integral_add (show Integrable (fun x => 2*(L/δ)*‖error u Z J x‖^2 +
    8*δ*L^2*ρ^2*u x) volume from h₁.add h₂) h₃,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.slice.mass
    (by positivity))) le_rfl

omit [Nontrivial E] in
theorem tested_front (h : Frame s c k L M δ 0 u p G Z J)
    (hd : 0 < δ) (hi : Integrable (fun x => ‖error u Z J x‖^2))
    (hL : 0 < L) (hη : 0 < η) (B : ℝ) (he : ‖e‖ ≤ ρ)
    (hC : Budget E s c k L M ρ C) :
    (∫ x, gapSq L B η e u x * (p x - C*billAt L B e u x)) ≤
      2*(L/δ) * (∫ x, ‖error u Z J x‖^2) + 8*δ*L^2*ρ^2*M := by
  have hv := tested_slice h hd hi hL hη B he
  have h₂ := hC.pay h.slice hη he
    (work_identity h.pressure h.field h.slice.zero hL hη B e)
  have ht := gap_test h.field h.slice.zero hL hη B e
  have heq : (fun x => gapSq L B η e u x * (p x - C*billAt L B e u x)) = fun x =>
      gapSq L B η e u x * p x - C * amountAt L B η e u x := by
    funext x; unfold amountAt gapSq; ring
  have hw := amount_int h.slice hL hη B e
  rw [heq,integral_sub (ht.mul_int h.time) (hw.const_mul C),integral_const_mul]
  linarith only [hv,h₂]

#print axioms tested_slice
#print axioms tested_front

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
