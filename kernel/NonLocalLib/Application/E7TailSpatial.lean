module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import NonLocalLib.Application.E7TailSpace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Riesz work and variations across the free boundary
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

def cost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (α c k a L M r : ℝ) :=
  tariff c k a L * (∫ y : E, gain 2 α y) + farCost α c k a r * (2*M)

def fee (α c k μ η B : ℝ) (e : E) (u : E → ℝ) (y : E) :=
  radial α y * ∫ x, bond c k μ η B e u y x

omit [Nontrivial E] in
theorem outside (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η) (hm : μ ∈ Icc 0 η)
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (he : ‖e‖ ≤ a)
    (hr : 0 < r) (ho : 1 ≤ α) (hy : r ≤ ‖y‖) :
    fee α c k μ η B e u y ≤ farCost α c k a r * visiting B η e u y := by
  unfold fee visiting
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((bond_int hu hB hη e c k μ y).const_mul _)
    ((visits_int hu hB hη e y).const_mul _) ?_
  intro x
  apply (turns_far hc hk ha (plane_pos hB e x) hm
    (rfl : over B η e u x = _) (hu.bounds x).1 hr ho hy (plane_dir he y)
    (hu.bounds (x+y)).1 (hu.bounds (x-y)).1).trans_eq
  unfold visits amount
  ring

omit [Nontrivial E] in
theorem all_directions (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η) (hm : μ ∈ Icc 0 η)
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (he : ‖e‖ ≤ a)
    (hr : 0 < r) (hr' : r ≤ 1) (ho : 1 ≤ α)
    (h₁ : a*r ≤ 1) (h₂ : c*a*r ≤ k) (y : E) :
    fee α c k μ η B e u y ≤
      tariff c k a L * (∫ x, amount B η e u x) * gain 2 α y +
        farCost α c k a r * visiting B η e u y := by
  rcases le_total ‖y‖ r with hy|hy
  · apply le_add_of_le_of_nonneg _
      (mul_nonneg (far_cost_nonneg hc hk ha hr _) (integral_nonneg (visits_nn hu _ _ _ _)))
    have h := near_sum hu hB hη hm hc hk he (y:=y)
      ((mul_le_mul_of_nonneg_left hy ha.le).trans h₁)
      ((mul_le_mul_of_nonneg_left hy (mul_pos hc ha).le).trans h₂)
    apply (mul_le_mul_of_nonneg_left h (show 0 ≤ radial α y by unfold radial; positivity)).trans_eq
    rw [gain,min_eq_left (hy.trans hr'),Real.rpow_two]
    ring
  · apply le_add_of_nonneg_of_le _ (outside hu hB hη hm hc hk ha he hr ho hy)
    have hT : 0 ≤ tariff c k a L := by have := hu.nn.1; unfold tariff bill; positivity
    exact mul_nonneg (mul_nonneg hT (integral_nonneg (hu.amount_nn B η e))) (gain_pos _ _ _)

#print axioms outside
#print axioms all_directions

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

def hole (E : Type*) [NormedAddCommGroup E] (n : ℕ) :=
  {y : E | ((n:ℝ)+1)⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ (n:ℝ)+1}

def InLimit (f : E → ℝ) (P : ℝ) : Prop :=
  (∀ n, IntegrableOn f (hole E n)) ∧
  Tendsto (fun n => ∫ y in hole E n, f y) atTop (𝓝 P)

structure Rate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (s c k a L M C : ℝ) : Prop where
  pos : 0 < C
  pay : ∃ r, 0 < r ∧ r ≤ 1 ∧ a*r ≤ 1 ∧ c*a*r ≤ k ∧
    cost E (order E s) c k a L M r + a^2 ≤ C

theorem rates (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (s L M : ℝ) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) :
    ∃ C, Rate E s c k a L M C := by
  let r := min (1:ℝ) (min (1/a) (k/(c*a)))
  let d := cost E (order E s) c k a L M r + a^2
  refine ⟨|d|+1,?_,?_⟩
  · positivity
  · refine ⟨r,by unfold r; positivity,min_le_left _ _,?_,?_,?_⟩
    · rw [mul_comm,← le_div_iff₀ ha]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm,← le_div_iff₀ (mul_pos hc ha)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (le_abs_self d).trans (le_add_of_nonneg_right one_pos.le)

theorem pressure_work (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η) (hm : μ ∈ Icc 0 η)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (he : ‖e‖ ≤ a) (hC : Rate E s c k a L M C)
    (hp : InLimit (fee (order E s) c k μ η B e u) P) :
    P ≤ (C-a^2) * (∫ x, amount B η e u x) := by
  obtain ⟨r,hr,hr',h₁,h₂,h₃⟩ := hC.pay
  let α := order E s
  have hα : (finrank ℝ E:ℝ) < α := by unfold α order; linarith [hs.2]
  have hα' : α < (finrank ℝ E:ℝ)+2 := by unfold α order; linarith [hs.1]
  have hdim : 1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=E)
  have hp₀ := gain_int (volume : Measure E) hα hα'
  obtain ⟨hi,hv⟩ := total_visits hu hB hη e
  let W := ∫ x, amount B η e u x
  have hw : 0 ≤ W := integral_nonneg (hu.amount_nn B η e)
  have hT : 0 ≤ tariff c k a L := by have := hu.nn.1; unfold tariff bill; positivity
  have hF := far_cost_nonneg hc hk ha hr α
  let b := fun y => tariff c k a L * W * gain 2 α y + farCost α c k a r * visiting B η e u y
  have hbi : Integrable b := (hp₀.const_mul _).add (hi.const_mul _)
  have hbn : ∀ y, 0 ≤ b y := fun y =>
    add_nonneg (mul_nonneg (mul_nonneg hT hw) (gain_pos _ _ _))
      (mul_nonneg hF (integral_nonneg (visits_nn hu _ _ _ _)))
  have hh : P ≤ ∫ y, b y := by
    apply le_of_tendsto' hp.2
    intro n
    exact (integral_mono (hp.1 n) hbi.integrableOn
      (all_directions hu hB hη hm hc hk ha he hr hr' (hdim.trans hα.le) h₁ h₂)).trans
        (setIntegral_le_integral hbi (Eventually.of_forall hbn))
  apply hh.trans
  unfold b
  rw [integral_add (hp₀.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
  have hb : cost E α c k a L M r ≤ C-a^2 := le_sub_iff_add_le.mpr h₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hw)
  unfold cost W
  linarith only [mul_le_mul_of_nonneg_left hv hF]

#print axioms rates
#print axioms pressure_work

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

theorem positive_power (p : ℕ) (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t => max t 0 ^ p) ((p:ℝ)*max x 0 ^ (p-1)) x := by
  have h₀ : (0:ℝ)^p = 0 := zero_pow (by omega)
  have h₁ : (0:ℝ)^(p-1) = 0 := zero_pow (by omega)
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le,h₁,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy),h₀]
  · rw [max_self,h₁,mul_zero]
    have ha : HasDerivWithinAt (fun t : ℝ => max t 0 ^ p) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro x hx; rw [max_eq_right (mem_Iic.mp hx),h₀]
      · rw [max_self,h₀]
    have hb : HasDerivWithinAt (fun t : ℝ => max t 0 ^ p) 0 (Ici 0) 0 := by
      have hx := hasDerivAt_pow p (0:ℝ)
      rw [h₁,mul_zero] at hx
      apply hx.hasDerivWithinAt.congr
      · intro x hx; rw [max_eq_left (mem_Ici.mp hx)]
      · rw [max_self]
    have hh := ha.union hb
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hh
  · rw [max_eq_left h.le]
    apply (hasDerivAt_pow p x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

theorem square_over (x : ℝ) : HasDerivAt (fun t => max t 0 ^ 2) (2 * max x 0) x := by
  simpa using positive_power 2 le_rfl x

theorem cube_over (x : ℝ) : HasDerivAt (fun t => max t 0 ^ 3) (3 * max x 0 ^ 2) x := by
  simpa using positive_power 3 (by decide) x

#print axioms positive_power
#print axioms square_over
#print axioms cube_over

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

/-- Continuous spatial gradient, tested along straight lines. -/
structure SlopeField (f : E → ℝ) (G : E → E) : Prop where
  cont : Continuous f
  grad : Continuous G
  line : ∀ x y : E, HasLineDerivAt ℝ f ⟪G x,y⟫ x y

structure Probe (f : E → ℝ) (G : E → E) : Prop extends SlopeField f G where
  small : HasCompactSupport f
  localG : HasCompactSupport G

def slope (B : ℝ) (e : E) (G : E → E) (x : E) := G x - plane B e x • e
def weight (B η : ℝ) (e : E) (u : E → ℝ) (x : E) := over B η e u x ^ 2
def tangent (B η : ℝ) (e : E) (u : E → ℝ) (G : E → E) (x : E) :=
  (2*over B η e u x) • slope B e G x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_line (B : ℝ) (e x y : E) :
    HasLineDerivAt ℝ (plane B e) (plane B e x * ⟪e,y⟫) x y := by
  unfold HasLineDerivAt
  simp_rw [plane_shift,real_inner_smul_right]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ⟪e,y⟫).exp.const_mul (plane B e x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem over_line (h : SlopeField u G) (B η : ℝ) (e x y : E) :
    HasDerivAt (fun t : ℝ => u (x+t • y) - cap B η e (x+t • y))
      ⟪slope B e G x,y⟫ 0 := by
  have hp := plane_line B e x y
  have hu := h.line x y
  unfold HasLineDerivAt at hp hu
  rw [slope,inner_sub_left,real_inner_smul_left]
  exact hu.sub (hp.add_const η)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem weight_field (h : SlopeField u G) (B η : ℝ) (e : E) :
    SlopeField (weight B η e u) (tangent B η e u G) := by
  have ho := over_cont h.cont B η e
  refine ⟨ho.pow 2,?_,?_⟩
  · have hg := h.grad
    unfold tangent slope plane
    fun_prop
  intro x y
  rw [tangent,real_inner_smul_left]
  have hh := (square_over _).comp (0:ℝ) (over_line h B η e x y)
  rw [zero_smul,add_zero] at hh
  exact hh

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem weight_test (h : SlopeField u G) (ht : Tendsto u (cocompact E) (𝓝 0))
    (hB : 0 < B) (he : 0 < η) (e : E) :
    Probe (weight B η e u) (tangent B η e u G) := by
  have hc := over_compact ht hB he e
  refine ⟨weight_field h B η e,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx; apply subset_closure
    exact fun hh => hx (by simp [weight,show over B η e u x = 0 from hh])
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx; apply subset_closure
    exact fun hh => hx (by simp [tangent,show over B η e u x = 0 from hh])

#print axioms plane_line
#print axioms over_line
#print axioms weight_field
#print axioms weight_test

end NonLocalLib.Application.E7Fifth.Viscous
