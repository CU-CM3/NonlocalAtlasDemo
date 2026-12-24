module

public import NonLocalLib.Application.P12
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

namespace NonLocalLib.Application.P12.Cohesion

/-!
# P12 · Unit-offset representation of the weighted cohesive force

The interaction measure is J(|ξ|) dξ / ωd on the unit ball. The
directional extension is divided by √(ε |ξ|). Integrating the force
and the energy in these coordinates makes the horizon dependence
of the constants explicit.
-/

variable {d : ℕ}

def unitDir (ξ : Space d) := ‖ξ‖⁻¹ • ξ
def invRoot (ξ : Space d) := (Real.sqrt ‖ξ‖)⁻¹

theorem unit_le (ξ : Space d) : ‖unitDir ξ‖ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [h, unitDir]
  · exact le_of_eq (by simpa [unitDir] using norm_smul_inv_norm (𝕜 := ℝ) h)

theorem projected (ξ a : Space d) : |⟪unitDir ξ,a⟫| ≤ ‖a‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_le ξ))

theorem unit_meas : Measurable (unitDir (d := d)) :=
  measurable_norm.inv.smul measurable_id

theorem root_meas : Measurable (invRoot (d := d)) := measurable_norm.sqrt.inv

structure Law (d : ℕ) where
  ε : ℝ
  radius : 0 < ε
  μ : Measure (Space d)
  finite : IsFiniteMeasure μ
  half : Integrable invRoot μ
  ω : Space d → ℝ
  meas : Measurable ω
  unit : ∀ x, ω x ∈ Icc (0 : ℝ) 1
  φ : ℝ → ℝ
  D : ℝ → ℝ
  hd : ∀ r, HasDerivAt φ (D r) r
  md : Measurable D
  nonneg : ∀ r, 0 ≤ φ r
  M : ℝ
  cap : ∀ r, φ r ≤ M
  C : ℝ
  pos : 0 ≤ C
  bound : ∀ r, |D r| ≤ C

namespace Law

variable (k : Law d)

def offset (ξ : Space d) := k.ε • ξ
def factor (ξ : Space d) := (Real.sqrt k.ε)⁻¹ * invRoot ξ
def product (x ξ : Space d) := k.ω x * k.ω (x + k.offset ξ)
def ext (u : Space d → Space d) (x ξ : Space d) :=
  k.factor ξ * ⟪unitDir ξ, u (x + k.offset ξ) - u x⟫
def integrand (u : Space d → Space d) (x ξ : Space d) :=
  (k.factor ξ * (k.product x ξ * k.D (k.ext u x ξ))) • unitDir ξ

def force (u : Space d → Space d) (x : Space d) :=
  (2 / k.ε) • ∫ ξ, k.integrand u x ξ ∂k.μ

def halfMoment := ∫ ξ, invRoot ξ ∂k.μ

theorem factor_pos (ξ : Space d) : 0 ≤ k.factor ξ := by unfold factor invRoot; positivity

theorem product_bound (x ξ : Space d) : k.product x ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (k.unit _).1 (k.unit _).1, (mul_le_of_le_one_left (k.unit _).1 (k.unit _).2).trans (k.unit _).2⟩

theorem factorInt : Integrable k.factor k.μ := k.half.const_mul _

theorem facEq : (∫ ξ, k.factor ξ ∂k.μ) = (Real.sqrt k.ε)⁻¹ * k.halfMoment :=
  integral_const_mul _ _

theorem half_pos : 0 ≤ k.halfMoment := integral_nonneg fun ξ => by unfold invRoot; positivity

theorem lip (a b : ℝ) : |k.φ a - k.φ b| ≤ k.C * |a-b| := by
  simp only [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (k.hd r).hasDerivWithinAt)
    (fun r _ => by simpa only [Real.norm_eq_abs] using k.bound r)
    (mem_univ b) (mem_univ a)

theorem offset_meas : Measurable k.offset := measurable_id.const_smul k.ε

theorem factor_meas : Measurable k.factor := measurable_const.mul root_meas

theorem measurableExt {u : Space d → Space d} (m : Measurable u) :
    Measurable (Function.uncurry (k.ext u)) := by
  have mo : Measurable (fun q : Space d × Space d => q.1 + k.offset q.2) :=
    measurable_fst.add (k.offset_meas.comp measurable_snd)
  exact (k.factor_meas.comp measurable_snd).mul
    ((unit_meas.comp measurable_snd).stronglyMeasurable.inner (𝕜 := ℝ)
      ((m.comp mo).sub (m.comp measurable_fst)).stronglyMeasurable).measurable

theorem single (u : Space d → Space d) (x ξ : Space d) :
    ‖k.integrand u x ξ‖ ≤ k.factor ξ * k.C := by
  rw [integrand, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (k.factor_pos ξ),
    abs_mul, abs_of_nonneg (k.product_bound x ξ).1]
  refine (mul_le_of_le_one_right (mul_nonneg (k.factor_pos ξ)
    (mul_nonneg (k.product_bound x ξ).1 (abs_nonneg _))) (unit_le ξ)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (k.product_bound x ξ).2).trans (k.bound _))
    (k.factor_pos ξ)

theorem termInt {u : Space d → Space d} (m : Measurable u) (x : Space d) :
    Integrable (k.integrand u x) k.μ := by
  have hm : Measurable (k.ext u x) := by
    have h : Measurable (fun ξ : Space d => (x,ξ)) := measurable_const.prodMk measurable_id
    have j := (k.measurableExt m).comp h
    exact j
  have mo : Measurable (k.product x) := measurable_const.mul
    (k.meas.comp (measurable_const.add k.offset_meas))
  have mt : Measurable (k.integrand u x) := (k.factor_meas.mul
    (mo.mul (k.md.comp hm))).smul unit_meas
  exact (k.factorInt.mul_const k.C).mono' mt.aestronglyMeasurable
    (.of_forall fun ξ => k.single u x ξ)

theorem force_bound (u : Space d → Space d) (x : Space d) :
    ‖k.force u x‖ ≤ 2 * k.C * k.halfMoment / (k.ε * Real.sqrt k.ε) := by
  have he := k.radius
  rw [force, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 / k.ε)]
  have b := norm_integral_le_of_norm_le (k.factorInt.mul_const k.C) (.of_forall (k.single u x))
  rw [integral_mul_const, k.facEq] at b
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 / k.ε)).trans_eq (by
    simp only [div_eq_mul_inv, mul_inv]
    ring)

def firstMoment := ∫ ξ, invRoot ξ ^ 2 ∂k.μ

def stability (L : ℝ) := 4 * L * k.firstMoment / k.ε ^ 2

theorem stability_pos {L : ℝ} (hl : 0 ≤ L) : 0 ≤ k.stability L := by
  have h : 0 ≤ k.firstMoment := integral_nonneg (fun _ => sq_nonneg _)
  unfold stability
  positivity

theorem factorSq : (∫ ξ, k.factor ξ ^ 2 ∂k.μ) = k.ε⁻¹ * k.firstMoment := by
  unfold factor firstMoment
  simp only [mul_pow, inv_pow, Real.sq_sqrt k.radius.le, integral_const_mul]

theorem squareInt (hi : Integrable (fun ξ => invRoot ξ ^ 2) k.μ) :
    Integrable (fun ξ => k.factor ξ ^ 2) k.μ := by
  unfold factor
  simp only [mul_pow]
  exact hi.const_mul _

theorem changeExt {u v : Space d → Space d} {a : ℝ}
    (e : ∀ x, ‖u x - v x‖ ≤ a) (x ξ : Space d) :
    |k.ext u x ξ - k.ext v x ξ| ≤ k.factor ξ * (2*a) := by
  rw [ext, ext, ← mul_sub, ← inner_sub_right, sub_sub_sub_comm, abs_mul,
    abs_of_nonneg (k.factor_pos ξ), two_mul]
  exact mul_le_mul_of_nonneg_left
    ((projected _ _).trans ((norm_sub_le _ _).trans (add_le_add (e _) (e _)))) (k.factor_pos ξ)

theorem changeTerm {u v : Space d → Space d} {L a : ℝ}
    (hl : 0 ≤ L) (lip : ∀ r s, |k.D r - k.D s| ≤ L*|r-s|)
    (e : ∀ x, ‖u x - v x‖ ≤ a) (x ξ : Space d) :
    ‖k.integrand u x ξ - k.integrand v x ξ‖ ≤ k.factor ξ ^ 2 * (2*L*a) := by
  rw [integrand, integrand, ← sub_smul, ← mul_sub, ← mul_sub, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (k.factor_pos ξ), abs_mul, abs_of_nonneg (k.product_bound x ξ).1]
  have hp := k.factor_pos ξ
  have hb := (k.product_bound x ξ).1
  refine (mul_le_of_le_one_right (by positivity) (unit_le ξ)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (k.product_bound x ξ).2).trans ((lip _ _).trans
      (mul_le_mul_of_nonneg_left (k.changeExt e x ξ) hl))) hp).trans_eq ?_
  ring

theorem changeForce {u v : Space d → Space d} {L a : ℝ}
    (hi : Integrable (fun ξ => invRoot ξ ^ 2) k.μ)
    (hl : 0 ≤ L) (lip : ∀ r s, |k.D r - k.D s| ≤ L*|r-s|)
    (mu : Measurable u) (mv : Measurable v)
    (e : ∀ x, ‖u x - v x‖ ≤ a) (x : Space d) :
    ‖k.force u x - k.force v x‖ ≤ k.stability L * a := by
  have he := k.radius
  rw [force, force, ← smul_sub, ← integral_sub (k.termInt mu x) (k.termInt mv x),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 / k.ε)]
  have b := norm_integral_le_of_norm_le ((k.squareInt hi).mul_const (2*L*a))
    (.of_forall (k.changeTerm hl lip e x))
  rw [integral_mul_const, k.factorSq] at b
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 / k.ε)).trans_eq (by
    unfold stability
    field_simp
    ring)

end Law

end NonLocalLib.Application.P12.Cohesion

end
