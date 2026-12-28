module

public import NonLocalLib.Application.N11HatEnergy
public import NonLocalLib.Application.N11
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · The fractional stiffness entries and the symmetric scaling

Use c = C(d,s)/2 for the whole-space form corresponding to (3).
Both linear maps use the same integrals. The exterior divergence
calculation for the boundary formulation is separate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace

variable {d : ℕ} {ι : Type*} [Fintype ι] {t c : ℝ} {φ : ι → Space d → ℝ}

abbrev Coeff (ι : Type*) := EuclideanSpace ℝ ι

def mixed (t : ℝ) (u v : Space d → ℝ) (z : Space d × Space d) :=
  ((u z.1-u z.2)*(v z.1-v z.2)) / dist z.1 z.2 ^ ((d:ℝ)+t)

def entry (t c : ℝ) (φ : ι → Space d → ℝ) (i j : ι) :=
  c * ∫ z, mixed t (φ i) (φ j) z ∂(volume.prod volume)

omit [Fintype ι] in
theorem entry_self (t c : ℝ) (φ : ι → Space d → ℝ) (i) :
    entry t c φ i i = c * energy t (φ i) := by
  simp only [entry,mixed,energy,loss,pow_two]

theorem mixed_integrable {u v : Space d → ℝ} (hm : Measurable u) (hn : Measurable v)
    (hu : Integrable (loss t u) (volume.prod volume))
    (hv : Integrable (loss t v) (volume.prod volume)) :
    Integrable (mixed t u v) (volume.prod volume) := by
  have he : Measurable (mixed t u v) := by unfold mixed; fun_prop
  refine (hu.add hv).mono' he.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,mixed,abs_div,abs_of_nonneg
    (rpow_nonneg dist_nonneg ((d:ℝ)+t)),Pi.add_apply,loss,loss,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  generalize u z.1 - u z.2 = a
  generalize v z.1 - v z.2 = b
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (a+b),sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

def stiffness (t c : ℝ) (φ : ι → Space d → ℝ) : Module.End ℝ (Coeff ι) where
  toFun a := WithLp.toLp 2 (fun i => ∑ j, entry t c φ i j * a j)
  map_add' a b := by
    ext i
    simp only [PiLp.add_apply,mul_add,sum_add_distrib]
  map_smul' r a := by
    ext i
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

def inverseRoot (t c : ℝ) (φ : ι → Space d → ℝ) : Module.End ℝ (Coeff ι) where
  toFun a := WithLp.toLp 2 (fun i => a i / √(entry t c φ i i))
  map_add' a b := by
    ext i
    simp only [PiLp.add_apply,add_div]
  map_smul' r a := by
    ext i
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

def symmetricStiffness (t c : ℝ) (φ : ι → Space d → ℝ) :=
  (inverseRoot t c φ).comp ((stiffness t c φ).comp (inverseRoot t c φ))

theorem symmetric_pair (v w : Coeff ι) :
    ⟪inverseRoot t c φ v,w⟫ = ⟪v,inverseRoot t c φ w⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [Real.inner_apply,Real.inner_apply]
  change v i / √(entry t c φ i i) * w i = v i * (w i / √(entry t c φ i i))
  ring

theorem euclidean_sq (a : Coeff ι) : ‖a‖^2 = ∑ i, (a i)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem diagonal_identity (hD : ∀ i, 0 < entry t c φ i i) (v : Coeff ι) :
    (∑ i, (inverseRoot t c φ v i)^2 * entry t c φ i i) = ‖v‖^2 := by
  rw [euclidean_sq]
  apply sum_congr rfl
  intro i _
  change (v i / √(entry t c φ i i))^2 * entry t c φ i i = (v i)^2
  rw [div_pow,sq_sqrt (hD i).le,div_mul_cancel₀ _ (hD i).ne']

theorem quadratic_density (t : ℝ) (φ : ι → Space d → ℝ) (a : ι → ℝ)
    (z : Space d × Space d) :
    loss t (field φ a) z = ∑ i, ∑ j, mixed t (φ i) (φ j) z * a j * a i := by
  simp only [loss,field,← sum_sub_distrib,← mul_sub,pow_two,sum_mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold mixed
  ring

-- claim: N11-t5@1
/-- Identify the quadratic form of the actual pairwise stiffness
matrix with the whole-space energy of the zero-extended interpolant.
No matrix inequality is taken as a hypothesis. -/
theorem stiffness_energy (hm : ∀ i, Measurable (φ i))
    (hj : ∀ i, Integrable (loss t (φ i)) (volume.prod volume))
    (a : Coeff ι) : ⟪stiffness t c φ a,a⟫ = c * energy t (field φ a) := by
  let f := fun i j z => mixed t (φ i) (φ j) z * a j * a i
  have hi i j (_ : j ∈ univ) : Integrable (f i j) (volume.prod volume) :=
    ((mixed_integrable (hm i) (hm j) (hj i) (hj j)).mul_const _).mul_const _
  have hs i (_ : i ∈ univ) := integrable_finsetSum _ (hi i)
  rw [PiLp.inner_apply]
  simp_rw [energy,quadratic_density]
  rw [integral_finsetSum _ hs,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply,integral_finsetSum _ (hi i)]
  change (∑ j, entry t c φ i j * a j) * a i =
    c * ∑ j, ∫ z, f i j z ∂(volume.prod volume)
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold f entry
  rw [integral_mul_const,integral_mul_const]
  ring

#print axioms stiffness_energy
#print axioms diagonal_identity
end NonLocalLib.Application.N11.Critical
