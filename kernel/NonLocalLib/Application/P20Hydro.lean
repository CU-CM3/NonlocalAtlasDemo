module

public import NonLocalLib.Application.P12BondLaw
public import NonLocalLib.Application.P20
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P20.State

open NonLocalLib.Application.P12.Cohesion


/-!
# P20 · A composed state force

The influence measure in scaled coordinates is J(|ξ|)dξ/ω_d. Both the
force at a bond and its response to a change of state are estimated
before spatial sampling. No bound on point evaluation in L² is used.
-/

structure Hydro (d : ℕ) extends Law d where
  G : ℝ → ℝ
  Lg : ℝ
  lg : 0 ≤ Lg
  law : ∀ a b, |G a - G b| ≤ Lg * |a-b|
  origin : G 0 = 0

namespace Hydro

variable {d : ℕ} (k : Hydro d)

def mass := k.μ.real univ

def stretch (u : Space d → Space d) (x ξ : Space d) :=
  k.ω (x + k.offset ξ) * ⟪unitDir ξ,u (x + k.offset ξ) - u x⟫

def state (u : Space d → Space d) (x : Space d) :=
  ∫ ξ, k.stretch u x ξ ∂k.μ

def term (u : Space d → Space d) (x ξ : Space d) :=
  (k.product x ξ * (k.G (k.state u (x + k.offset ξ)) + k.G (k.state u x))) • unitDir ξ

def volumeForce (u : Space d → Space d) (x : Space d) :=
  (k.ε^2)⁻¹ • ∫ ξ, k.term u x ξ ∂k.μ

def response (u : Space d → Space d) (x : Space d) :=
  k.toLaw.force u x + k.volumeForce u x

def rate (L : ℝ) := k.toLaw.stability L + (4 * k.Lg * k.mass^2) / k.ε^2

theorem mass_pos : 0 ≤ k.mass := measureReal_nonneg

theorem rate_pos {L : ℝ} (h : 0 ≤ L) : 0 ≤ k.rate L :=
  add_nonneg (k.toLaw.stability_pos h)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) k.lg) (sq_nonneg _)) (sq_nonneg _))

variable {u v : Space d → Space d} {a : ℝ}

def Bounded (u : Space d → Space d) := ∃ B : ℝ, ∀ z, ‖u z‖ ≤ B

theorem stretch_meas (hu : Measurable u) :
    Measurable (Function.uncurry (k.stretch u)) := by
  have x : Measurable (@Prod.fst (Space d) (Space d)) := measurable_fst
  have z := x.add (k.offset_meas.comp measurable_snd)
  exact (k.meas.comp z).mul ((unit_meas.comp measurable_snd).inner
    ((hu.comp z).sub (hu.comp x)))

theorem stretch_gap (e : ∀ z, ‖u z - v z‖ ≤ a) (x ξ : Space d) :
    ‖k.stretch u x ξ - k.stretch v x ξ‖ ≤ 2*a := by
  rw [stretch,stretch,← mul_sub,← inner_sub_right,sub_sub_sub_comm,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.unit _).1,two_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (k.unit _).2).trans
    ((projected _ _).trans ((norm_sub_le _ _).trans (add_le_add (e _) (e _))))

theorem stretch_int (hu : Measurable u) (b : Bounded u) (x : Space d) :
    Integrable (k.stretch u x) k.μ := by
  let _ := k.finite
  obtain ⟨B,h⟩ := b
  have m : Measurable (k.stretch u x) :=
    (k.stretch_meas hu).comp (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound m.aestronglyMeasurable (2*B)
  refine .of_forall fun ξ => ?_
  have g : ∀ z, ‖u z - (0 : Space d → Space d) z‖ ≤ B := fun z => by simpa using h z
  simpa only [stretch, Pi.zero_apply,sub_zero,sub_self,inner_zero_right,mul_zero]
    using k.stretch_gap g x ξ

theorem state_gap (hu : Measurable u) (hv : Measurable v)
    (b : Bounded u) (c : Bounded v) (e : ∀ z, ‖u z - v z‖ ≤ a) (x : Space d) :
    |k.state u x - k.state v x| ≤ 2*a*k.mass := by
  let _ := k.finite
  rw [← Real.norm_eq_abs,state,state,← integral_sub (k.stretch_int hu b x) (k.stretch_int hv c x)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (k.stretch_gap e x))

theorem term_meas (hu : Measurable u) (x : Space d) : Measurable (k.term u x) := by
  let _ := k.finite
  have h : LipschitzWith ⟨k.Lg,k.lg⟩ k.G := LipschitzWith.of_dist_le_mul
    fun a b => by simpa only [Real.dist_eq] using! k.law a b
  have p := measurable_const (a := x) |>.add k.offset_meas
  have m : Measurable (k.state u) :=
    (k.stretch_meas hu).stronglyMeasurable.integral_prod_right.measurable
  exact (measurable_const.mul (k.meas.comp p)).mul
    ((h.continuous.measurable.comp (m.comp p)).add measurable_const) |>.smul unit_meas

theorem term_gap (hu : Measurable u) (hv : Measurable v)
    (b : Bounded u) (c : Bounded v) (e : ∀ z, ‖u z - v z‖ ≤ a) (x ξ : Space d) :
    ‖k.term u x ξ - k.term v x ξ‖ ≤ 4 * k.Lg * k.mass * a := by
  have h (y : Space d) := (k.law (k.state u y) (k.state v y)).trans
    (mul_le_mul_of_nonneg_left (k.state_gap hu hv b c e y) k.lg)
  rw [term,term,← sub_smul,← mul_sub,add_sub_add_comm,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (k.product_bound _ _).1]
  refine (mul_le_of_le_one_right (mul_nonneg (k.product_bound _ _).1 (abs_nonneg _))
    (unit_le _)).trans ?_
  exact (mul_le_of_le_one_left (abs_nonneg _) (k.product_bound _ _).2).trans
    (((abs_add_le _ _).trans (add_le_add (h _) (h _))).trans_eq (by ring))

theorem term_int (hu : Measurable u) (b : Bounded u) (x : Space d) :
    Integrable (k.term u x) k.μ := by
  let _ := k.finite
  obtain ⟨B,h⟩ := b
  have g : ∀ z, ‖u z - (0 : Space d → Space d) z‖ ≤ B := fun z => by simpa using h z
  apply Integrable.of_bound (k.term_meas hu x).aestronglyMeasurable (4*k.Lg*k.mass*B)
  refine .of_forall fun ξ => ?_
  have z : Bounded (0 : Space d → Space d) := ⟨0, by simp⟩
  have q (x : Space d) : k.term 0 x ξ = 0 := by simp [term,state,stretch,k.origin]
  simpa only [q,sub_zero] using k.term_gap hu measurable_zero ⟨B,h⟩ z g x ξ

theorem changeVolume (hu : Measurable u) (hv : Measurable v)
    (b : Bounded u) (c : Bounded v) (e : ∀ z, ‖u z - v z‖ ≤ a) (x : Space d) :
    ‖k.volumeForce u x - k.volumeForce v x‖ ≤ 4 * k.Lg * k.mass^2 / k.ε^2 * a := by
  let _ := k.finite
  rw [volumeForce,volumeForce,← smul_sub,← integral_sub (k.term_int hu b x)
    (k.term_int hv c x),norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (k.ε^2)⁻¹)]
  have j := norm_integral_le_of_norm_le_const (μ := k.μ) (f := fun ξ =>
    k.term u x ξ - k.term v x ξ) (Eventually.of_forall (k.term_gap hu hv b c e x))
  exact (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (k.ε^2)⁻¹)).trans_eq
    (by unfold mass; ring)

theorem changeForce {L : ℝ} (hi : Integrable (fun ξ => invRoot ξ ^ 2) k.μ)
    (hl : 0 ≤ L) (lip : ∀ r s, |k.D r - k.D s| ≤ L*|r-s|)
    (hu : Measurable u) (hv : Measurable v)
    (b : Bounded u) (c : Bounded v)
    (e : ∀ x, ‖u x - v x‖ ≤ a) (x : Space d) :
    ‖k.response u x - k.response v x‖ ≤ k.rate L * a := by
  rw [response,response,add_sub_add_comm,rate,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (k.toLaw.changeForce hi hl lip hu hv e x)
    (k.changeVolume hu hv b c e x))

#print axioms changeForce

end Hydro

end NonLocalLib.Application.P20.State
end
