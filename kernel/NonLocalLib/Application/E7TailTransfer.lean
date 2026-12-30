module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import NonLocalLib.Application.E7TailSmoothTests
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Weak gradients and annular pressure tests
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

def bend (u : E → ℝ) (y x : E) := u (x+y)+u (x-y)-2*u x
def skew (u : E → ℝ) (y x : E) := u (x+y)-u (x-y)

omit [Nontrivial E] in
theorem bend_int (h : Integrable u) (y : E) : Integrable (bend u y) :=
  ((h.comp_add_right y).add (h.comp_sub_right y)).sub (h.const_mul 2)

omit [Nontrivial E] in
theorem skew_int (h : Integrable u) (y : E) : Integrable (skew u y) :=
  (h.comp_add_right y).sub (h.comp_sub_right y)

omit [Nontrivial E] in
theorem wash_bend (n : ℕ) (hu : Integrable u) (y : E) :
    wash n (bend u y) = bend (wash n u) y := by
  have l₁ : LocallyIntegrable (fun z => u (z+y)-u z) :=
    ((hu.comp_add_right y).sub hu).locallyIntegrable
  have l₂ : LocallyIntegrable (fun z => u z-u (z+ -y)) :=
    (hu.sub (hu.comp_add_right (-y))).locallyIntegrable
  have heq : bend u y = fun z => (u (z+y)-u z)-(u z-u (z+ -y)) := by
    funext z; rw [bend,← sub_eq_add_neg]; ring
  rw [heq,wash_sub n l₁ l₂,wash_sub n (hu.comp_add_right y).locallyIntegrable hu.locallyIntegrable,
    wash_sub n hu.locallyIntegrable (hu.comp_add_right (-y)).locallyIntegrable]
  funext x
  simp only [wash_move,bend,sub_eq_add_neg]
  ring

omit [Nontrivial E] in
theorem wash_skew (n : ℕ) (hu : Integrable u) (y : E) :
    wash n (skew u y) = skew (wash n u) y := by
  have heq : skew u y = fun z => u (z+y)-u (z+ -y) := by
    funext z; rw [skew,← sub_eq_add_neg]
  rw [heq,wash_sub n (hu.comp_add_right y).locallyIntegrable
    (hu.comp_add_right (-y)).locallyIntegrable]
  funext x
  simp only [wash_move,skew,sub_eq_add_neg]

omit [Nontrivial E] in
theorem cut_pair (hf : Continuous f) (hh : HasCompactSupport f) (hp : Integrable p) :
    Integrable (fun x => f x * p x) := by
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuous hf
  exact hp.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hB)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem pair_small (h : HasCompactSupport V) (y : E) :
    HasCompactSupport (fun x => ⟪V x,y⟫) :=
  limited h (by intro x hx; simp [hx])

#print axioms bend_int
#print axioms skew_int
#print axioms wash_bend
#print axioms wash_skew
#print axioms cut_pair
#print axioms pair_small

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
theorem split_action (hu : Integrable u) (hf : Continuous f) (hh : HasCompactSupport f)
    (hv : Continuous V) (hg : HasCompactSupport V) (α c k : ℝ) (y : E) :
    action α c k u f V y = radial α y *
      (k * (∫ x, f x * bend u y x) + c * (∫ x, ⟪V x,y⟫ * skew u y x)) := by
  have h₁ := cut_pair hf hh (bend_int hu y)
  have h₂ := cut_pair (hv.inner continuous_const) (pair_small hg y) (skew_int hu y)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (h₁.const_mul k) (h₂.const_mul c)]
  unfold action interaction bend skew
  simp only [mul_assoc]

omit [Nontrivial E] in
theorem action_move (n : ℕ) (hu : Integrable u) (hm : Measurable u)
    (hf : Continuous f) (hh : HasCompactSupport f)
    (hv : Continuous V) (hg : HasCompactSupport V) (α c k : ℝ) :
    action α c k (wash n u) f V = action α c k u (wash n f) (wash n V) := by
  have hi := (hv.integrable_of_hasCompactSupport hg (μ:=volume)).locallyIntegrable
  funext y
  have hb : Measurable (bend u y) := by unfold bend; fun_prop
  have hs : Measurable (skew u y) := by unfold skew; fun_prop
  have heq : wash n (fun z => ⟪V z,y⟫) = fun x => ⟪wash n V x,y⟫ := by
    funext x
    rw [wash_pair n hi]
    rfl
  rw [split_action (wash_integrable n hu) hf hh hv hg,split_action hu
    (wash_cont n (hf.integrable_of_hasCompactSupport hh).locallyIntegrable) (wash_small n hh)
    (wash_cont n hi) (wash_small n hg),
    ← wash_bend n hu,← wash_skew n hu,
    wash_scalar n hf hh (bend_int hu y) hb,
    wash_scalar n (hv.inner continuous_const) (pair_small hg y) (skew_int hu y) hs,heq]

#print axioms split_action
#print axioms action_move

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

def tip (n : ℕ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (moll n) x)

omit [Nontrivial E] in
theorem tip_probe (n : ℕ) : Probe (moll n : E → ℝ) (tip n) := by
  have hh : HasCompactSupport (moll n : E → ℝ) := (bump E n).hasCompactSupport_normed
  have hd : ContDiff ℝ 1 (moll n : E → ℝ) := (bump E n).contDiff_normed (n:=1)
  refine ⟨⟨hd.continuous,?_,?_⟩,hh,?_⟩
  · exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hd.continuous_fderiv one_ne_zero)
  · intro x y
    have ht := ((hd.differentiable one_ne_zero x).hasFDerivAt.hasGradientAt.hasFDerivAt).hasLineDerivAt y
    rw [InnerProductSpace.toDual_apply_apply] at ht
    exact ht
  · exact limited (hh.fderiv ℝ) (by intro x hx; simp [tip,hx])

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Probe.forward (h : Probe f G) (z : E) :
    Probe (fun x => f (x-z)) (fun x => G (x-z)) := by
  refine ⟨⟨h.cont.comp (continuous_id.sub continuous_const),
    h.grad.comp (continuous_id.sub continuous_const),?_⟩,
    h.small.comp_homeomorph (Homeomorph.subRight z),
    h.localG.comp_homeomorph (Homeomorph.subRight z)⟩
  intro x y
  have hh := h.toSlopeField.line_at x z y 0
  rw [zero_smul,add_zero] at hh
  exact hh

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Probe.backward (h : Probe f G) (z : E) :
    Probe (fun x => f (z-x)) (fun x => -G (z-x)) := by
  refine ⟨⟨h.cont.comp (continuous_const.sub continuous_id),
    (h.grad.comp (continuous_const.sub continuous_id)).neg,?_⟩,
    h.small.comp_homeomorph (Homeomorph.subLeft z),
    (h.localG.comp_homeomorph (Homeomorph.subLeft z)).neg⟩
  intro x y
  have hh := h.line (z-x) (-y)
  rw [inner_neg_left]
  rw [inner_neg_right] at hh
  unfold HasLineDerivAt at hh ⊢
  apply hh.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by dsimp only; rw [smul_neg]; congr 1; abel

#print axioms tip_probe
#print axioms Probe.forward
#print axioms Probe.backward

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

/-- Spatial first derivatives in the distributional sense. -/
def WeakGradient (u : E → ℝ) (G : E → E) :=
  ∀ f V, Probe f V → ∀ y, (∫ z, f z * ⟪G z,y⟫) = -(∫ z, u z * ⟪V z,y⟫)

def pulse (n : ℕ) (V : E → E) (x : E) := ∫ z, ⟪tip n (x-z), V z⟫

omit [Nontrivial E] in
theorem pulse_cont (n : ℕ) (hv : LocallyIntegrable V) : Continuous (pulse n V) := by
  have hh := tip_probe (E:=E) n
  have heq : pulse n V =
      MeasureTheory.convolution (tip n) V (innerSL ℝ) volume := by
    funext x
    rw [convolution_eq_swap]
    rfl
  rw [heq]
  exact hh.localG.continuous_convolution_left _ hh.grad hv

omit [Nontrivial E] in
theorem pulse_int (n : ℕ) (hv : LocallyIntegrable V) (x : E) :
    Integrable (fun z => ⟪tip n (x-z), V z⟫) :=
  ((tip_probe n).localG.convolutionExists_left (innerSL ℝ)
    (tip_probe n).grad hv x).integrable_swap

#print axioms pulse_cont
#print axioms pulse_int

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
theorem pulse_pair (h : Probe f G) (hv : LocallyIntegrable V) (hm : Measurable V)
    (n : ℕ) :
    (∫ x, f x * pulse n V x) = -(∫ x, ⟪G x,wash n V x⟫) := by
  have hb := tip_probe (E:=E) n
  let g := fun p : E × E => f p.1 * ⟪tip n (p.1-p.2), V p.2⟫
  have hi : Integrable g (volume.prod volume) := by
    apply packet_int h.cont h.small hb.grad hb.localG hv
    · have hf := h.cont
      have hG := hb.grad
      unfold g
      fun_prop
    intro x y
    dsimp only [g]
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)
  have heq : (∫ x, f x * pulse n V x) = ∫ p, g p ∂volume.prod volume := by
    rw [integral_prod _ hi]
    simp only [g,pulse,integral_const_mul]
  rw [heq,integral_prod_symm _ hi,wash_dual n h.grad h.localG hv hm,← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only [g]
  have hf := hb.forward z
  rw [h.pairing (V:=fun x => tip n (x-z)) (V z) hf.cont (hf.grad.inner continuous_const)
    (fun x => hf.line x (V z)),wash_pair n
      (h.grad.integrable_of_hasCompactSupport h.localG).locallyIntegrable]
  simp_rw [moll_flip n z _,mul_comm (moll n _)]

#print axioms pulse_pair

end NonLocalLib.Application.E7Fifth.Viscous
