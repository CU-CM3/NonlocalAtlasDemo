module

public import NonLocalLib.Application.P3Static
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
# P3 · Fourth moments and the stationary Fourier multiplier

We work in the paper's angular-frequency coordinates. The radial density
includes the coefficient and is cut off outside the horizon. We do not
assume a finite mass or a finite second moment at the origin.
-/

structure Radial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  k : ℝ → ℝ
  meas : Measurable k
  nonneg : ∀ r, 0 ≤ r → 0 ≤ k r
  δ : ℝ
  radius : δ ∈ Ioc (0:ℝ) 1
  cut : ∀ r, δ < r → k r = 0
  finite : Integrable (fun z : E => k ‖z‖ * ‖z‖ ^ 4)
  positive : 0 < ∫ z : E, k ‖z‖ * ‖z‖ ^ 4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def elastic (μ : ℝ) (ξ : E) : E →ₗ[ℝ] E where
  toFun v := μ • (‖ξ‖^2 • v + (2 * ⟪ξ,v⟫) • ξ)
  map_add' := by
    intro v w
    simp only [inner_add_right,mul_add,add_smul,smul_add]
    abel
  map_smul' := by
    intro a v
    simp only [inner_smul_right,RingHom.id_apply,smul_add,smul_smul]
    simp only [mul_assoc,mul_left_comm,mul_comm]

namespace Radial

variable (K : Radial E)

def weight (z : E) := K.k ‖z‖ * ‖z‖^4

def τ := ∫ z, K.weight z

def normalized (r : ℝ) :=
  ((finrank ℝ E : ℝ) / K.τ) * (K.k r * r^2)

theorem profile : Profile E K.normalized := by
  have h : 0 < K.τ := K.positive
  have e : (fun z : E => K.normalized ‖z‖ * ‖z‖^2) =
      (fun z => (finrank ℝ E : ℝ) / K.τ * K.weight z) := by
    funext z
    unfold normalized weight
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact measurable_const.mul (K.meas.mul (measurable_id.pow_const 2))
  · intro r hr
    have := K.nonneg r hr
    unfold normalized
    positivity
  · intro r hr
    simp only [normalized,K.cut r (K.radius.2.trans_lt hr),zero_mul,mul_zero]
  · rw [e]
    exact K.finite.const_mul _
  rw [e,integral_const_mul]
  exact div_mul_cancel₀ _ h.ne'

def product (ξ v w z : E) := K.k ‖z‖ * (⟪ξ,z⟫ * ⟪ξ,z⟫ * ⟪v,z⟫ * ⟪w,z⟫)

theorem angular [Nontrivial E] (ξ v w : E) :
    (∫ z, K.product ξ v w z) = K.τ /
      ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) *
      (‖ξ‖ ^ 2 * ⟪v,w⟫ + 2 * ⟪ξ,v⟫ * ⟪ξ,w⟫) := by
  have eq : four K.normalized ξ ξ v w =
      fun z => (finrank ℝ E : ℝ) / K.τ * K.product ξ v w z := by
    funext z
    by_cases hz : z = 0
    · simp [hz,four,product]
    have p := norm_pos_iff.mpr hz
    unfold four normalized product
    rw [mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : ‖z‖^2 ≠ 0)]
    ring
  have t : 0 < K.τ := K.positive
  have d : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  have a := K.profile.four_twice ξ v w
  rw [eq,integral_const_mul] at a
  rw [← a]
  field_simp

def term (ξ v z : E) :=
  (K.k ‖z‖ * gap ⟪ξ,z⟫ * ⟪v,z⟫) • z

def mainTerm (ξ v z : E) :=
  (K.k ‖z‖ * (⟪ξ,z⟫^2 / 2) * ⟪v,z⟫) • z

theorem estimate (ξ v z : E) :
    ‖K.term ξ v z‖ ≤ ‖K.mainTerm ξ v z‖ ∧
    ‖K.mainTerm ξ v z‖ ≤ K.weight z * (‖ξ‖^2 / 2 * ‖v‖) ∧
    ‖K.mainTerm ξ v z - K.term ξ v z‖ ≤
      K.weight z * (K.δ^2 * ‖ξ‖^4 / 24 * ‖v‖) := by
  have kp := K.nonneg ‖z‖ (norm_nonneg _)
  have p := abs_real_inner_le_norm ξ z
  have q := abs_real_inner_le_norm v z
  have cut : ‖z‖ ≤ K.δ ∨ K.k ‖z‖ = 0 :=
    (le_or_gt ‖z‖ K.δ).imp_right (K.cut _)
  have g := NonLocalLib.Kernel.Symbol.nonneg ⟪ξ,z⟫
  have H : ⟪ξ,z⟫ ^ 2 ≤ (‖ξ‖ * ‖z‖)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) p 2
  unfold term mainTerm weight
  simp only [← sub_smul,norm_smul,Real.norm_eq_abs]
  constructor
  · simp only [abs_mul,abs_of_nonneg g,abs_of_nonneg
      (by positivity : 0 ≤ ⟪ξ,z⟫^2/2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (upper _) (abs_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  constructor
  · simp only [abs_mul,abs_of_nonneg kp,
      abs_of_nonneg (by positivity : 0 ≤ ⟪ξ,z⟫^2/2)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H (by norm_num)) kp) q
      (abs_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_
    ring
  rw [← sub_mul,← mul_sub]
  have u := defect ⟪ξ,z⟫
  rw [abs_mul,abs_mul,abs_of_nonneg kp,abs_of_nonneg u.1]
  rcases cut with h|h
  · have h₄ : ⟪ξ,z⟫ ^ 4 ≤ (‖ξ‖ * ‖z‖)^4 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) H 2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (u.2.trans (div_le_div_of_nonneg_right h₄ (by norm_num))) kp) q
      (abs_nonneg _) (by positivity)) (norm_nonneg _)).trans ?_
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
          (by positivity)) (by norm_num)) (norm_nonneg _)) (by positivity))
    ring
  simp [h]

theorem integrable_main (ξ v : E) : Integrable (K.mainTerm ξ v) := by
  apply (K.finite.mul_const (‖ξ‖^2 / 2 * ‖v‖)).mono'
  · have := K.meas
    unfold mainTerm
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun z => (K.estimate ξ v z).2.1

theorem integrable (ξ v : E) : Integrable (K.term ξ v) := by
  apply (K.integrable_main ξ v).mono
  · have := K.meas
    unfold term gap
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun z => (K.estimate ξ v z).1

def matrix (ξ : E) : E →ₗ[ℝ] E where
  toFun v := ∫ z, K.term ξ v z
  map_add' := by
    intro v w
    rw [← integral_add (K.integrable ξ v) (K.integrable ξ w)]
    apply integral_congr_ae
    filter_upwards with z
    rw [term,inner_add_left,mul_add,add_smul]
    rfl
  map_smul' := by
    intro a v
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    rw [term,term,inner_smul_left,conj_trivial,smul_smul,mul_left_comm]

theorem semidefinite (ξ v : E) : 0 ≤ ⟪K.matrix ξ v,v⟫ := by
  change 0 ≤ ⟪∫ z, K.term ξ v z,v⟫
  rw [real_inner_comm,← integral_inner (K.integrable ξ v)]
  apply integral_nonneg
  intro z
  change 0 ≤ ⟪v,K.term ξ v z⟫
  rw [term,real_inner_smul_right, mul_assoc _ ⟪v,z⟫,← pow_two]
  exact mul_nonneg (mul_nonneg (K.nonneg _ (norm_nonneg _))
    (NonLocalLib.Kernel.Symbol.nonneg _)) (sq_nonneg _)

def modulus := K.τ / (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2))

theorem main [Nontrivial E] (ξ v : E) :
    (∫ z, K.mainTerm ξ v z) = elastic K.modulus ξ v := by
  apply ext_inner_left ℝ
  intro w
  rw [← integral_inner (K.integrable_main ξ v)]
  change _ = ⟪w, K.modulus • (‖ξ‖^2 • v + (2 * ⟪ξ,v⟫) • ξ)⟫
  have e : (fun z => ⟪w,K.mainTerm ξ v z⟫) = fun z => (1:ℝ)/2 * K.product ξ v w z := by
    funext z
    rw [mainTerm,real_inner_smul_right,product]
    ring
  rw [e,integral_const_mul,K.angular,real_inner_smul_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm w v,real_inner_comm w ξ]
  unfold modulus
  have d : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  field_simp

theorem upperBound (ξ v : E) :
    ‖K.matrix ξ v‖ ≤ K.τ * (‖ξ‖^2 / 2 * ‖v‖) := by
  change ‖∫ z, K.term ξ v z‖ ≤ _
  refine (norm_integral_le_of_norm_le
    (K.finite.mul_const (‖ξ‖^2 / 2 * ‖v‖)) ?_).trans_eq ?_
  · exact Eventually.of_forall fun z => (K.estimate ξ v z).1.trans (K.estimate ξ v z).2.1
  rw [integral_mul_const]
  rfl

theorem remainder [Nontrivial E] (ξ v : E) :
    ‖elastic K.modulus ξ v - K.matrix ξ v‖ ≤ K.τ * (K.δ^2 * ‖ξ‖^4 / 24 * ‖v‖) := by
  rw [← K.main]
  change ‖(∫ z, K.mainTerm ξ v z) - (∫ z, K.term ξ v z)‖ ≤ _
  rw [← integral_sub (K.integrable_main ξ v) (K.integrable ξ v)]
  refine (norm_integral_le_of_norm_le
    (K.finite.mul_const (K.δ^2 * ‖ξ‖^4 / 24 * ‖v‖)) ?_).trans_eq ?_
  · exact Eventually.of_forall fun z => (K.estimate ξ v z).2.2
  rw [integral_mul_const]
  rfl

theorem matrix_meas {X : Type*} [MeasurableSpace X] {u v : X → E}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => K.matrix (u x) (v x)) := by
  have hm : Measurable (fun p : X × E => K.term (u p.1) (v p.1) p.2) := by
    have := K.meas
    unfold term gap
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable [Nontrivial E] {μ : ℝ}

theorem pointwise {K : ℕ → Radial E}
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ))) (ξ v : E) :
    Tendsto (fun n => (K n).matrix ξ v) atTop (𝓝 (elastic μ ξ v)) := by
  have d : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  have l : Tendsto (fun n => (K n).modulus) atTop (𝓝 μ) := by
    have t := hτ.div_const (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2))
    rw [mul_comm _ μ,mul_div_cancel_right₀ _ (by positivity)] at t
    exact t
  have q : Tendsto (fun n => elastic (K n).modulus ξ v) atTop (𝓝 (elastic μ ξ v)) :=
    l.smul tendsto_const_nhds
  have a : Tendsto (fun n => elastic (K n).modulus ξ v - (K n).matrix ξ v)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (K n).remainder ξ v) ?_
    simpa using hτ.mul (((((hδ.pow 2).mul_const (‖ξ‖^4)).div_const 24).mul_const ‖v‖))
  simpa only [sub_sub_cancel,sub_zero] using q.sub a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem balance {ξ v b : E} (hm : 0 < μ)
    (h : v + elastic μ ξ v = b) :
    μ * ‖ξ‖^2 * ‖v‖ ≤ ‖b‖ := by
  by_cases hv : v = 0
  · simp [hv]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  refine le_trans ?_ (real_inner_le_norm b v)
  rw [← h,inner_add_left,real_inner_self_eq_norm_sq]
  change _ ≤ ‖v‖^2 + ⟪μ • (‖ξ‖^2 • v + (2 * ⟪ξ,v⟫) • ξ),v⟫
  rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  nlinarith only [sq_nonneg ‖v‖,mul_nonneg hm.le (sq_nonneg ⟪ξ,v⟫)]

private theorem relative {K : ℕ → Radial E} (hm : 0 < μ)
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    {D : ℝ} (hD : ∀ n, (K n).τ ≤ D) {ξ v b : E}
    (h : v + elastic μ ξ v = b) (n : ℕ) :
    ‖elastic μ ξ v - (K n).matrix ξ v‖ ≤ D/μ * ‖b‖ := by
  have p := (show 0 < (K n).τ from (K n).positive).trans_le (hD n)
  have bound (m : ℕ) : ‖(K m).matrix ξ v‖ ≤ (D/(2*μ)) * ‖b‖ := by
    refine ((K m).upperBound ξ v).trans ?_
    refine (mul_le_mul_of_nonneg_right (hD m) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (balance hm h) (by positivity))
    field_simp
  have e := le_of_tendsto (pointwise hδ hτ ξ v).norm (Eventually.of_forall bound)
  refine (norm_sub_le _ _).trans ((add_le_add e (bound n)).trans_eq ?_)
  ring

-- claim: P3-t2-19@1
/-- Theorem 2.19, pp. 228–229. For an arbitrary sequence of horizons
shrinking to zero, convergence of the fourth moments implies convergence
in the varying graph norm and in L². The solution representatives satisfy
the two resolvent equations in Fourier coordinates. The frequency can be
duplicated to carry the real and imaginary components independently. -/
theorem stationary {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {K : ℕ → Radial E} (hm : 0 < μ)
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    {ξ x b : X → E} {y : ℕ → X → E}
    (hu : Measurable ξ) (hx : Measurable x) (hy : ∀ n, Measurable (y n))
    (hb : Integrable (fun r => ‖b r‖^2) ν)
    (he : ∀ r, x r + elastic μ (ξ r) (x r) = b r)
    (hn : ∀ n r, y n r + (K n).matrix (ξ r) (y n r) = b r) :
    Tendsto (fun n => ∫ r, ‖y n r - x r + (K n).matrix (ξ r) (y n r - x r)‖^2 ∂ν)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ r, ‖y n r - x r‖^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hτ.bddAbove_range
  have bd (n : ℕ) : (K n).τ ≤ D := hD (mem_range_self n)
  refine P3Static.stationary (A := fun r => elastic μ (ξ r))
    (M := fun n r => (K n).matrix (ξ r)) (C := D/μ) he hn
    (fun n r v => (K n).semidefinite (ξ r) v)
    (Eventually.of_forall fun r => pointwise hδ hτ (ξ r) (x r))
    (fun n => Eventually.of_forall fun r => relative hm hδ hτ bd (he r) n) hb ?_ ?_
  · intro n
    have m := (hy n).sub hx
    exact (m.add ((K n).matrix_meas hu m)).norm.pow_const 2 |>.aestronglyMeasurable
  intro n
  exact ((hy n).sub hx).norm.pow_const 2 |>.aestronglyMeasurable

#print axioms stationary

end Radial

end NonLocalLib.Application.P3.Moment
end
