module

public import NonLocalLib.Application.P3Radial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Real.Pi.Bounds
public import NonLocalLib.Kernel.FractionalSymbol
public import NonLocalLib.Kernel.FourthMoments
public import NonLocalLib.Kernel.Symbol
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P3.Moment

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Symbol

/-!
# P3 · Energy and graph norms for the singular power law

The horizon can be used as length unit. In the rescaled bond coordinate
z the coefficient k includes the change of variables and the dyadic
scaling. The conjugate frequency in this coordinate is δ times the
physical angular frequency. We estimate both matrix norms directly,
without assuming a measurable choice of eigenvectors.
-/

namespace Radial

open NonLocalLib.Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Radial E} {α : ℝ}

/-- Two inequalities of (2.25), stated for the coefficient k = cδ/σ
in the chosen spatial units after multiplying through by r². -/
structure PowerLaw (K : Radial E) (α : ℝ) where
  frac : α ∈ Ioo (0:ℝ) 1
  a : ℝ
  b : ℝ
  ap : 0 < a
  bp : 0 < b
  lower : ∀ r ∈ Ioo (0:ℝ) K.δ,
    a * r ^ (-(finrank ℝ E : ℝ) - 2*α) ≤ K.k r * r^2
  upper : ∀ r > 0,
    K.k r * r^2 ≤ b * r ^ (-(finrank ℝ E : ℝ) - 2*α)

namespace PowerLaw

variable (P : PowerLaw K α)

theorem upperBound [Nontrivial E] {e : E} (he : ‖e‖ = 1) (ξ v : E) :
    ‖K.matrix ξ v‖ ≤ (P.b * Fractional.symbol α e) * ‖ξ‖^(2*α) * ‖v‖ := by
  have m := Fractional.density_integrable P.frac.1 P.frac.2 ξ
  change ‖∫ z, K.term ξ v z‖ ≤ _
  refine (norm_integral_le_of_norm_le (m.const_mul (P.b*‖v‖)) ?_).trans_eq ?_
  · filter_upwards with z
    have kp := K.nonneg ‖z‖ (norm_nonneg _)
    have gp := Symbol.nonneg ⟪ξ,z⟫
    by_cases hz : z = 0
    · simp [hz,term,Fractional.density,Symbol.gap]
    rw [term,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg kp,abs_of_nonneg gp]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm v z) (mul_nonneg kp gp)) (norm_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_right (P.upper _ (norm_pos_iff.mpr hz))
      (mul_nonneg gp (norm_nonneg v))
    unfold Fractional.density Fractional.weight
    convert h using 1 <;> ring
  rw [integral_const_mul]
  change P.b * ‖v‖ * Fractional.symbol α ξ = _
  rw [Fractional.symbol_eq P.frac.1 he]
  ring

private theorem compare {r s : ℝ} (hr : r ∈ Ioc (0:ℝ) K.δ) (hs : s ∈ Ioo (0:ℝ) 1) :
    P.a/P.b * (s^2/s^(2*α)) * K.k r ≤ s^(finrank ℝ E) * s^4 * K.k (s*r) := by
  have a := P.ap
  have b := P.bp
  have p := hs.1
  have q := hr.1
  have t := P.lower (s*r) ⟨mul_pos p q,(mul_lt_of_lt_one_left q hs.2).trans_le hr.2⟩
  have e : s ^ (-(finrank ℝ E : ℝ) - 2*α) =
      (s^(finrank ℝ E) * s^(2*α))⁻¹ := by
    rw [show -(finrank ℝ E : ℝ) - 2*α = -((finrank ℝ E : ℝ) + 2*α) by ring,
      Real.rpow_neg p.le,Real.rpow_add p,Real.rpow_natCast]
  rw [Real.mul_rpow p.le q.le,e] at t
  have w := mul_le_mul_of_nonneg_left (P.upper r q) (show 0 ≤ P.a/P.b *
      (s^(finrank ℝ E) * s^(2*α))⁻¹ from by positivity)
  have j : P.a/P.b * (s^(finrank ℝ E) * s^(2*α))⁻¹ * (K.k r * r^2) ≤
      K.k (s*r) * (s*r)^2 := w.trans (by
    refine le_trans (le_of_eq ?_) t
    field_simp)
  have j' := mul_le_mul_of_nonneg_right j
    (show 0 ≤ s^(finrank ℝ E) * s^2 / r^2 from by positivity)
  convert j' using 1 <;> field_simp

def factor (s : ℝ) := 2 * (P.a/P.b) * (s^2/s^(2*α)) * (2/Real.pi^2)

private theorem on_bond {ξ : E} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (h : ‖ξ‖ * s = 1)
    (v z : E) :
    P.factor s * ⟪v,K.mainTerm ξ v z⟫ ≤
      s^(finrank ℝ E) * ⟪v,K.term ξ v (s • z)⟫ := by
  have p := hs.1
  by_cases hz : z = 0
  · simp [hz,mainTerm,term]
  have zp := norm_pos_iff.mpr hz
  rw [mainTerm,term,real_inner_smul_right,real_inner_smul_right]
  by_cases r : ‖z‖ ≤ K.δ
  · have a : |⟪ξ,s • z⟫| ≤ Real.pi := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul_of_nonneg p.le,← mul_assoc,h,one_mul]
      exact (r.trans K.radius.2).trans (by linarith [Real.pi_gt_three])
    have gp := Symbol.lower a
    rw [real_inner_smul_right] at gp
    rw [real_inner_smul_right,real_inner_smul_right,norm_smul_of_nonneg p.le]
    have kp := K.nonneg (s*‖z‖) (mul_pos p zp).le
    have j := mul_le_mul_of_nonneg_right (P.compare ⟨zp,r⟩ hs)
      (show 0 ≤ 2/Real.pi^2 * ⟪ξ,z⟫^2 * ⟪v,z⟫^2 from by positivity)
    have b := mul_le_mul_of_nonneg_left gp
      (show 0 ≤ s^(finrank ℝ E) * K.k (s*‖z‖) * (s*⟪v,z⟫)^2 from by positivity)
    unfold factor
    linarith only [j,b]
  rw [K.cut _ (lt_of_not_ge r),zero_mul,zero_mul,zero_mul,mul_zero]
  rw [mul_assoc _ ⟪v,s • z⟫,← pow_two]
  exact mul_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (K.nonneg _ (norm_nonneg _)) (Symbol.nonneg _)) (sq_nonneg _))

variable [Nontrivial E]

private theorem compare_integrals {ξ : E} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (h : ‖ξ‖ * s = 1) (v : E) :
    P.factor s * ⟪v,elastic K.modulus ξ v⟫ ≤ ⟪v,K.matrix ξ v⟫ := by
  have f := (K.integrable_main ξ v).const_inner (𝕜 := ℝ) v
  have g := (K.integrable ξ v).const_inner (𝕜 := ℝ) v
  have i := integral_mono (f.const_mul (P.factor s))
    ((g.comp_smul hs.1.ne').const_mul (s^(finrank ℝ E))) (P.on_bond hs h v)
  rw [integral_const_mul,integral_const_mul,integral_inner (K.integrable_main ξ v),K.main] at i
  have e := Measure.integral_comp_smul_of_nonneg volume
    (fun z => ⟪v,K.term ξ v z⟫) s (hR := hs.1.le)
  rw [e,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hs.1.ne'),
    one_mul,integral_inner (K.integrable ξ v)] at i
  exact i

def constant := 2 * (P.a/P.b) * (2/Real.pi^2) * K.modulus

theorem constant_pos : 0 < P.constant := by
  have a := P.ap
  have b := P.bp
  have m : 0 < K.τ := K.positive
  have d : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  unfold constant modulus
  positivity

theorem lowerBound {ξ : E} (hξ : 1 < ‖ξ‖) (v : E) :
    P.constant * ‖ξ‖^(2*α) * ‖v‖^2 ≤ ⟪v,K.matrix ξ v⟫ := by
  have h : 0 < ‖ξ‖ := zero_lt_one.trans hξ
  have u := P.compare_integrals (s := ‖ξ‖⁻¹) ⟨inv_pos.mpr h,inv_lt_one_of_one_lt₀ hξ⟩
    (mul_inv_cancel₀ h.ne') v
  change P.factor _ * ⟪v,K.modulus • (‖ξ‖^2 • v + (2 * ⟪ξ,v⟫) • ξ)⟫ ≤ _ at u
  rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,real_inner_comm v ξ,← mul_assoc] at u
  have p : P.factor ‖ξ‖⁻¹ * K.modulus * ‖ξ‖^2 = P.constant * ‖ξ‖^(2*α) := by
    unfold factor constant
    rw [Real.inv_rpow h.le]
    field_simp
  have q : 0 ≤ P.factor ‖ξ‖⁻¹ * K.modulus := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos h)
    rw [p]
    exact mul_nonneg P.constant_pos.le (by positivity)
  refine le_trans ?_ u
  rw [← p,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ q
  exact le_add_of_nonneg_right (by nlinarith only [sq_nonneg ⟪v,ξ⟫])

def low := min (1/2) P.constant

def high (e : E) := max 1 (P.b * Fractional.symbol α e)

def H (α : ℝ) (ξ : E) := 1 + ‖ξ‖^(2*α)

theorem low_pos : 0 < P.low := lt_min (by norm_num) P.constant_pos

omit [Nontrivial E] in
theorem high_pos (e : E) : 0 < P.high e := zero_lt_one.trans_le (le_max_left _ _)

theorem energy_lower (ξ v : E) :
    P.low * H α ξ * ‖v‖^2 ≤ ⟪v,v + K.matrix ξ v⟫ := by
  rw [inner_add_right,real_inner_self_eq_norm_sq]
  rcases le_or_gt ‖ξ‖ 1 with h|h
  · have i : H α ξ ≤ 2 := by
      have p := P.frac.1
      unfold H
      linarith only [Real.rpow_le_one (norm_nonneg _) h (show 0 ≤ 2*α from by positivity)]
    have m := K.semidefinite ξ v
    rw [real_inner_comm] at m
    exact (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul
      (show P.low ≤ 1/2 from min_le_left _ _) i (by unfold H; positivity)
        (by norm_num)).trans (by norm_num))).trans (le_add_of_nonneg_right m)
  unfold H
  rw [mul_add,mul_one,add_mul]
  apply add_le_add (mul_le_of_le_one_left (sq_nonneg _)
    ((min_le_left _ _).trans (by norm_num)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (by positivity)) (sq_nonneg _)).trans (P.lowerBound h v)

theorem graph_upper {e : E} (he : ‖e‖ = 1) (ξ v : E) :
    ‖v + K.matrix ξ v‖ ≤ P.high e * H α ξ * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  unfold H
  rw [mul_add,mul_one,add_mul]
  refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)) ?_
  exact (P.upperBound he ξ v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))

theorem graph_lower (ξ v : E) :
    P.low * H α ξ * ‖v‖ ≤ ‖v + K.matrix ξ v‖ := by
  by_cases h : v = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [mul_assoc,← pow_two,mul_comm (‖v + K.matrix ξ v‖)]
  exact (P.energy_lower ξ v).trans (real_inner_le_norm _ _)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- A norm comparison requires integrability in both directions.
In particular, a nonintegrable spectral density cannot be assigned
norm zero by the fallback value of the Bochner integral. -/
def Equivalent (ν : Measure X) (m h : X → ℝ) (l r : ℝ) : Prop :=
  (Integrable m ν ↔ Integrable h ν) ∧
    (Integrable h ν →
      l * (∫ x, h x ∂ν) ≤ (∫ x, m x ∂ν) ∧
      (∫ x, m x ∂ν) ≤ r * (∫ x, h x ∂ν))

private theorem compareNorms {m h : X → ℝ} {l r : ℝ} (hl : 0 < l)
    (mm : Measurable m) (mh : Measurable h)
    (hp : ∀ x, 0 ≤ h x) (lower : ∀ x, l * h x ≤ m x)
    (upper : ∀ x, m x ≤ r * h x) : Equivalent ν m h l r := by
  have hm (x : X) := (mul_nonneg hl.le (hp x)).trans (lower x)
  have i : Integrable h ν → Integrable m ν := by
    intro j
    apply (j.const_mul r).mono' mm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hm x)]
    exact upper x
  refine ⟨⟨?_,i⟩,fun j => ?_⟩
  · intro j
    apply (j.const_mul l⁻¹).mono' mh.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hp x),le_inv_mul_iff₀ hl]
    exact lower x
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (j.const_mul l) (i j) lower,integral_mono (i j) (j.const_mul r) upper⟩

-- claim: P3-t2-14@1
/-- Theorem 2.14, (2.25)–(2.27), pp. 225–226. On the Fourier side
the two squared Sobolev weights are H and H², respectively, for
H = 1 + |ξ|^(2α). Both graph comparisons are proved with constants
independent of the choice of Fourier field and polarization. -/
theorem equivalent (Q : PowerLaw K α) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ν : Measure X) (ξ u : X → E), Measurable ξ → Measurable u →
      Equivalent ν (fun x => ⟪u x,u x + K.matrix (ξ x) (u x)⟫)
        (fun x => H α (ξ x) * ‖u x‖^2) c C ∧
      Equivalent ν (fun x => ‖u x + K.matrix (ξ x) (u x)‖^2)
        (fun x => H α (ξ x)^2 * ‖u x‖^2) (c^2) (C^2) := by
  obtain ⟨z,hz⟩ := exists_ne (0 : E)
  let e : E := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨Q.low,Q.high e,Q.low_pos,Q.high_pos e,?_⟩
  intro μ ξ u hξ hu
  have hm := hu.add (K.matrix_meas hξ hu)
  have h : Measurable (fun x => H α (ξ x)) :=
    measurable_const.add (hξ.norm.pow_const (2*α))
  have hp (x : X) : 0 ≤ H α (ξ x) := by unfold H; positivity
  constructor
  · apply compareNorms (h := fun x => H α (ξ x) * ‖u x‖^2) Q.low_pos (hu.inner hm) (h.mul (hu.norm.pow_const 2))
      (fun x => mul_nonneg (hp x) (sq_nonneg _))
    · intro x
      rw [← mul_assoc]
      exact Q.energy_lower _ _
    intro x
    refine (real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (Q.graph_upper he _ _) (norm_nonneg (u x))).trans_eq
      (by ring)
  apply compareNorms (h := fun x => H α (ξ x)^2 * ‖u x‖^2)
    (m := fun x => ‖u x + K.matrix (ξ x) (u x)‖^2) (sq_pos_of_pos Q.low_pos) (hm.norm.pow_const 2)
    ((h.pow_const 2).mul (hu.norm.pow_const 2)) (fun x => by positivity)
  · intro x
    rw [← mul_pow,← mul_pow,← mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg Q.low_pos.le (hp x)) (norm_nonneg _))
      (Q.graph_lower _ _) 2
  intro x
  rw [← mul_pow,← mul_pow,← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (Q.graph_upper he _ _) 2

#print axioms equivalent

end PowerLaw

end Radial

end NonLocalLib.Application.P3.Moment
end
