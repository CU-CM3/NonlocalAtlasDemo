module

public import NonLocalLib.Application.P9Bond
public import NonLocalLib.Application.P9Expansion
public import NonLocalLib.Application.P9Jets
public import NonLocalLib.Kernel.FourthMoments
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P9.Linear.Kernel

open Set MeasureTheory Filter Topology Module
open NonLocalLib.Application.P9.Interior NonLocalLib.Application.P9Expansion
open scoped RealInnerProductSpace

variable {d : ℕ} (K : Kernel d)

/-!
# P9 · A signed isotropic fourth moment

Polarizing the radial quartic and taking its double trace identifies
the signed coefficient. No normalization of a signed measure is needed.
-/

def absFourth (z : V d) := |K.modulus ‖z‖| * ‖z‖^4

def signedFourth (z : V d) := K.modulus ‖z‖ * ‖z‖^4

def τ := ∫ z, K.signedFourth z

theorem absFourth_le (z : V d) : K.absFourth z ≤ K.kernel z * K.δ^2 := by
  by_cases h : ‖z‖ < K.δ
  · have e : K.absFourth z = K.kernel z * ‖z‖^2 := by unfold absFourth kernel; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.le 2) (K.nonneg _)
  simp [absFourth,kernel,K.zero _ (le_of_not_gt h)]

theorem absFourth_int : Integrable K.absFourth := by
  apply (K.finite.mul_const (K.δ^2)).mono'
  · have := K.meas
    unfold absFourth
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (by unfold absFourth; positivity : 0 ≤ K.absFourth z)]
  exact K.absFourth_le z

theorem moment_le : K.τ ≤ K.mass * K.δ^2 := by
  have g : Integrable K.signedFourth := by
    apply K.absFourth_int.mono'
    · have := K.meas
      unfold signedFourth
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    filter_upwards with z
    simp only [signedFourth,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖z‖^4)]
    exact le_rfl
  unfold τ mass
  rw [← integral_mul_const]
  refine integral_mono g (K.finite.mul_const _) fun z => le_trans ?_ (K.absFourth_le z)
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

def quartic (a b c v z : V d) :=
  K.modulus ‖z‖ * (⟪a,z⟫ * ⟪b,z⟫ * ⟪c,z⟫ * ⟪v,z⟫)

theorem quartic_int (a b c v : V d) : Integrable (K.quartic a b c v) := by
  apply (K.absFourth_int.mul_const (‖a‖ * ‖b‖ * ‖c‖ * ‖v‖)).mono'
  · have := K.meas
    unfold quartic
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  filter_upwards with z
  simp only [quartic, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (mul_le_mul (abs_real_inner_le_norm a z) (abs_real_inner_le_norm b z)
      (abs_nonneg _) (by positivity)) (abs_real_inner_le_norm c z) (abs_nonneg _)
        (by positivity)) (abs_real_inner_le_norm v z) (abs_nonneg _) (by positivity))
    (abs_nonneg _)).trans_eq ?_
  unfold absFourth
  ring

theorem fourth_radial {e : V d} (he : ‖e‖ = 1) (u : V d) :
    (∫ z, K.quartic u u u u z) = ‖u‖^4 * ∫ z, K.quartic e e e e z := by
  let k (r : ℝ) := K.modulus r * r^2
  have q (a : V d) :
      NonLocalLib.Kernel.Isotropic.four k a a a a = K.quartic a a a a := by
    funext z
    by_cases hz : z = 0
    · simp [hz,NonLocalLib.Kernel.Isotropic.four,quartic]
    rw [NonLocalLib.Kernel.Isotropic.four,quartic]
    unfold k
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]
  rw [← q,← q,NonLocalLib.Kernel.Isotropic.fourth_radial k he]

theorem two_pairs {e : V d} (he : ‖e‖ = 1) (u v : V d) :
    (∫ z, K.quartic u u v v z) =
      (∫ z, K.quartic e e e e z) / 3 * (‖u‖^2 * ‖v‖^2 + 2 * ⟪u,v⟫^2) := by
  have h : (∫ z, K.quartic (u+v) (u+v) (u+v) (u+v) z) +
      (∫ z, K.quartic (u-v) (u-v) (u-v) (u-v) z) =
      2 * (∫ z, K.quartic u u u u z) + 2 * (∫ z, K.quartic v v v v z) +
      12 * (∫ z, K.quartic u u v v z) := by
    have i := K.quartic_int
    rw [← integral_add (i ..) (i ..), ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add ((i ..).const_mul _) ((i ..).const_mul _)]
    have j := ((i u u u u).const_mul (2:ℝ)).add ((i v v v v).const_mul (2:ℝ))
    erw [← integral_add j ((i u u v v).const_mul (12:ℝ))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.add_apply,quartic,inner_add_left,inner_sub_left]
    ring
  rw [K.fourth_radial he (u+v),K.fourth_radial he (u-v),K.fourth_radial he u,
    K.fourth_radial he v,show ‖u+v‖^4 = (‖u+v‖^2)^2 by ring,
    show ‖u-v‖^4 = (‖u-v‖^2)^2 by ring,norm_add_sq_real,norm_sub_sq_real] at h
  linarith only [h]

def prefactor := K.τ / ((d:ℝ) * (d+2:ℝ))

theorem unit [NeZero d] {e : V d} (he : ‖e‖ = 1) :
    (∫ z, K.quartic e e e e z) / 3 = K.prefactor := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let m := (∫ z, K.quartic e e e e z) / 3
  have split (z : V d) :
      ∑ i, ∑ j, K.quartic (b i) (b i) (b j) (b j) z = K.signedFourth z := by
    have g (i j : Fin d) : K.quartic (b i) (b i) (b j) (b j) z =
        K.modulus ‖z‖ * (⟪b i,z⟫^2 * ⟪b j,z⟫^2) := by unfold quartic; ring
    simp_rw [g,← Finset.mul_sum,b.sum_sq_inner_right]
    rw [← Finset.sum_mul,b.sum_sq_inner_right,signedFourth]
    ring
  have row (i : Fin d) : (∑ j, ∫ z, K.quartic (b i) (b i) (b j) (b j) z) =
      m * (d+2:ℝ) := by
    simp_rw [fun j => K.two_pairs he (b i) (b j), b.orthonormal.1,one_pow,one_mul]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,b.sum_sq_inner_left,
      b.orthonormal.1]
    simp [m]
  have e : K.τ = (d:ℝ) * (m * (d+2:ℝ)) := by
    unfold τ
    simp_rw [← split]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => K.quartic_int (b i) (b i) (b j) (b j))]
    have e (i : Fin d) : (∫ z, ∑ j, K.quartic (b i) (b i) (b j) (b j) z) =
        m * (d+2:ℝ) := by
      rw [integral_finsetSum _ (fun j _ => K.quartic_int ..),row]
    simp_rw [e]
    simp
  unfold prefactor
  rw [e]
  change m = _
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp

theorem mixed [NeZero d] (u a b : V d) :
    (∫ z, K.quartic u u a b z) = K.prefactor *
      (‖u‖^2 * ⟪a,b⟫ + 2 * ⟪u,a⟫ * ⟪u,b⟫) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ 0
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
  have h : (∫ z, K.quartic u u (a+b) (a+b) z) - (∫ z, K.quartic u u (a-b) (a-b) z) =
      4 * ∫ z, K.quartic u u a b z := by
    rw [← integral_sub (K.quartic_int ..) (K.quartic_int ..),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [quartic,inner_add_left,inner_sub_left]
    ring
  rw [K.two_pairs he u (a+b),K.two_pairs he u (a-b),K.unit he,norm_add_sq_real,norm_sub_sq_real,
    inner_add_right,inner_sub_right] at h
  linarith only [h]

theorem angular [NeZero d] (u v a b : V d) :
    (∫ z, K.quartic u v a b z) = K.prefactor *
      (⟪u,v⟫ * ⟪a,b⟫ + ⟪u,a⟫ * ⟪v,b⟫ + ⟪v,a⟫ * ⟪u,b⟫) := by
  have h : (∫ z, K.quartic (u+v) (u+v) a b z) - (∫ z, K.quartic (u-v) (u-v) a b z) =
      4 * ∫ z, K.quartic u v a b z := by
    rw [← integral_sub (K.quartic_int ..) (K.quartic_int ..),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [quartic,inner_add_left,inner_sub_left]
    ring
  rw [K.mixed,K.mixed,norm_add_sq_real,norm_sub_sq_real] at h
  simp only [inner_add_left,inner_sub_left] at h
  linarith only [h]

#print axioms angular



end NonLocalLib.Application.P9.Linear.Kernel
end
