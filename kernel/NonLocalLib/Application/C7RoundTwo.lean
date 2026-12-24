module

public import NonLocalLib.Application.C7
public import NonLocalLib.Kernel.Fractional
public import NonLocalLib.Kernel.Increment
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C7

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The projected bond in the unit increment direction, with value zero at z = 0. -/
def projected (u : X → X) (z x : X) : ℝ := ⟪u (x+z) - u x, ‖z‖⁻¹ • z⟫

theorem projectedBound (u : X → X) (z x : X) :
    projected u z x ^ 2 ≤ 2 * (‖u (x+z)‖ ^ 2 + ‖u x‖ ^ 2) := by
  by_cases hz : z = 0
  · simp [hz, projected]
  have h : |projected u z x| ≤ ‖u (x+z) - u x‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.trans (norm_sub_le _ _)) 2
  rw [sq_abs] at hh
  nlinarith only [hh,sq_nonneg (‖u (x+z)‖ - ‖u x‖)]

-- claim: C7-result-3@1
/-- Lemma 2.9, tail estimate used in (2.15). Integrate the squared projected
differences over any integrable nonnegative omitted kernel. The upper bound
has factor four times the omitted mass, hence vanishes as that mass tends
to zero. The Fourier lower bound on the full double cone remains separate. -/
theorem projectedTail [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {u : X → X} (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖ ^ 2))
    {K : X → ℝ} (hK : Integrable K) (hpos : ∀ z, 0 ≤ K z) :
    Integrable (fun p : X × X => K p.1 * projected u p.1 p.2 ^ 2) (volume.prod volume) ∧
    (∫ z, ∫ x, K z * projected u z x ^ 2) ≤ (∫ z, K z) * (4 * ∫ x, ‖u x‖ ^ 2) := by
  let M := ∫ x, ‖u x‖ ^ 2
  have hrow (z : X) : Integrable (fun x => projected u z x ^ 2) ∧
      (∫ x, projected u z x ^ 2) ≤ 4 * M := by
    have hm : Measurable (fun x => projected u z x ^ 2) := by unfold projected; fun_prop
    have hz : Integrable (fun x => ‖u (x+z)‖ ^ 2) :=
      (measurePreserving_add_right volume z).integrable_comp_of_integrable hi
    have top := (hz.add hi).const_mul 2
    have h : Integrable (fun x => projected u z x ^ 2) := by
      refine top.mono' hm.aestronglyMeasurable ?_
      filter_upwards with x
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using projectedBound u z x
    refine ⟨h,(integral_mono h top (projectedBound u z)).trans_eq ?_⟩
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hz hi, integral_add_right_eq_self (fun x => ‖u x‖ ^ 2)]
    unfold M
    ring
  let G := fun p : X × X => K p.1 * projected u p.1 p.2 ^ 2
  have hG : AEStronglyMeasurable G (volume.prod volume) := by
    have hm : Measurable (fun p : X × X => projected u p.1 p.2 ^ 2) := by unfold projected; fun_prop
    exact hK.1.comp_fst.mul hm.aestronglyMeasurable
  have le (z : X) : (∫ x, G (z,x)) ≤ K z * (4*M) := by
    simp only [G, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrow z).2 (hpos z)
  have integrable : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff hG).mpr ⟨ae_of_all _ fun z => (hrow z).1.const_mul (K z), ?_⟩
    refine (hK.mul_const (4*M)).mono' hG.norm.integral_prod_right' ?_
    filter_upwards with z
    have hn (x : X) : 0 ≤ G (z,x) := mul_nonneg (hpos z) (sq_nonneg _)
    simp only [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (integral_nonneg hn)]
    exact le z
  refine ⟨integrable, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono integrable.integral_prod_left (hK.mul_const _) le

#print axioms projectedTail

-- claim: C7-result-6@1
/-- Theorem 3.1, whole-space L² estimate of Lemma 3.3 for a localized
equation. From the symbol lower bound, Fourier equation and bounded tail
derive L² integrability and a squared estimate at order 2s. Establishing
the cutoff commutator, Plancherel identification and the symbol bounds
for a given cone are separate. -/
theorem localizedRegularity [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {U F : X → V}
    (M R : X → V → V) {a b s : ℝ} (ha : 0 < a)
    (hu : Measurable U) (hi : Integrable (fun ξ => ‖U ξ‖ ^ 2))
    (hf : Integrable (fun ξ => ‖F ξ‖ ^ 2))
    (low : ∀ᵐ ξ ∂volume, ∀ v, a * (‖ξ‖ ^ (2*s) * ‖v‖) ≤ ‖M ξ v‖)
    (tail : ∀ᵐ ξ ∂volume, ∀ v, ‖R ξ v‖ ≤ b * ‖v‖)
    (eq : ∀ᵐ ξ ∂volume, M ξ (U ξ) = F ξ + R ξ (U ξ)) :
    Integrable (fun ξ => (‖ξ‖ ^ (2*s) * ‖U ξ‖)^2) ∧
    a^2 * (∫ ξ, (‖ξ‖ ^ (2*s) * ‖U ξ‖)^2) ≤
      2 * ((∫ ξ, ‖F ξ‖^2) + b^2 * ∫ ξ, ‖U ξ‖^2) := by
  let H := fun ξ => (‖ξ‖ ^ (2*s) * ‖U ξ‖)^2
  let G := fun ξ => 2 * (‖F ξ‖^2 + b^2 * ‖U ξ‖^2)
  have hG : Integrable G := (hf.add (hi.const_mul _)).const_mul _
  have bd : ∀ᵐ ξ ∂volume, a^2 * H ξ ≤ G ξ := by
    filter_upwards [low, tail, eq] with ξ hl hr he
    have h := hl (U ξ)
    rw [he] at h
    have h' := h.trans ((norm_add_le _ _).trans (add_le_add_right (hr _) _))
    have h'' := pow_le_pow_left₀ (by positivity) h' 2
    unfold H G
    nlinarith only [h'',sq_nonneg (‖F ξ‖ - b * ‖U ξ‖)]
  have hh : Integrable H := by
    have hm : Measurable H := by unfold H; fun_prop
    refine (hG.div_const (a^2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [bd] with ξ hξ
    rw [Real.norm_of_nonneg (show 0 ≤ H ξ from sq_nonneg _), le_div_iff₀ (by positivity),mul_comm]
    exact hξ
  refine ⟨hh, ?_⟩
  rw [← integral_const_mul]
  refine (integral_mono_ae (hh.const_mul _) hG bd).trans_eq ?_
  unfold G
  rw [integral_const_mul, integral_add hf (hi.const_mul _), integral_const_mul]

#print axioms localizedRegularity

def radialBlock (a b : ℝ) (e x : X) := a • x + (b * ⟪e,x⟫) • e

-- claim: C7-result-7@1
/-- Theorem 3.2, multiplier inversion in Lemma 3.5. For the full-direction
symbol with positive coefficients, prove its explicit longitudinal-transverse
inverse on a unit frequency direction. The integral formula for the
coefficients, Lᵖ transform bounds and localization are not addressed. -/
theorem fullDirectionInverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : X) (he : ‖e‖ = 1) (x : X) :
    radialBlock a⁻¹ (-b / (a * (a+b))) e (radialBlock a b e x) = x ∧
    radialBlock a b e (radialBlock a⁻¹ (-b / (a * (a+b))) e x) = x := by
  have hp : 0 < a + b := by positivity
  simp only [radialBlock, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, smul_add, smul_smul, inv_mul_cancel₀ ha.ne',
    mul_inv_cancel₀ ha.ne', one_smul, add_assoc, ← add_smul]
  constructor <;> rw [add_eq_left] <;> apply smul_eq_zero.mpr <;> left <;> field_simp <;> ring

#print axioms fullDirectionInverse

end NonLocalLib.Application.C7
