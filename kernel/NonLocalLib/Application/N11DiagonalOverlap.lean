module

public import NonLocalLib.Application.N11PatchBound
public import NonLocalLib.Kernel.JumpSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N11 · An upper diagonal bound independent of the refinement ratio

At a pair of spatial points the two sets of active nodal basis functions
can have at most 2(d+1) indices in their union. Apply Cauchy–Schwarz
before integration to keep the estimate independent of the node count.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Finset
open scoped Classical

variable {d : ℕ} {t : ℝ} {ι : Type*} [Fintype ι]
  {φ : ι → Space d → ℝ}

def field (φ : ι → Space d → ℝ) (a : ι → ℝ) (x : Space d) :=
  ∑ i, a i * φ i x

def active (φ : ι → Space d → ℝ) (x : Space d) :=
  ({i | φ i x ≠ 0} : Finset ι)

theorem nodal_difference (a : ι → ℝ) (x y : Space d)
    (hx : (active φ x).card ≤ d+1) (hy : (active φ y).card ≤ d+1) :
    (field φ a x - field φ a y)^2 ≤ (2*((d:ℝ)+1)) *
      ∑ i, a i ^ 2 * (φ i x - φ i y)^2 := by
  let S := active φ x ∪ active φ y
  let f := fun i => a i * (φ i x - φ i y)
  have hc : (S.card:ℝ) ≤ 2*((d:ℝ)+1) := by
    have h : S.card ≤ 2*(d+1) := (card_union_le ..).trans
      ((Nat.add_le_add hx hy).trans_eq (two_mul (d+1)).symm)
    exact_mod_cast h
  have he : field φ a x - field φ a y = ∑ i ∈ S, f i := by
    simp only [field,← sum_sub_distrib,← mul_sub]
    symm
    apply sum_subset (subset_univ S)
    intro i _ hi
    simp only [S,active,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hi
    simp [f,hi.1,hi.2]
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rw [he]
  refine h.trans (mul_le_mul hc ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h' := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun i => (f i)^2)
    (fun i _ _ => sq_nonneg _)
  simpa only [f,mul_pow] using h'

theorem loss_bound (t : ℝ) (a : ι → ℝ) (z : Space d × Space d)
    (hx : (active φ z.1).card ≤ d+1) (hy : (active φ z.2).card ≤ d+1) :
    loss t (field φ a) z ≤ 2*((d:ℝ)+1) * ∑ i, (a i)^2 * loss t (φ i) z := by
  unfold loss
  refine (div_le_div_of_nonneg_right (nodal_difference a _ _ hx hy) (by positivity)).trans_eq ?_
  rw [mul_div_assoc,sum_div]
  simp only [mul_div_assoc]

-- claim: N11-t5@1
/-- The upper Rayleigh bound by the diagonal, by integration of the
actual nodal increments. No restrictions on relative sizes of the
different cells are used. The support bound counts active basis
functions almost everywhere, including the zero extension. -/
theorem diagonal_upper (a : ι → ℝ)
    (hm : ∀ i, Measurable (φ i))
    (hj : ∀ i, Integrable (loss t (φ i)) (volume.prod volume))
    (hφ : ∀ᵐ x ∂volume, (active φ x).card ≤ d+1) :
    Integrable (loss t (field φ a)) (volume.prod volume) ∧
    energy t (field φ a) ≤ 2*((d:ℝ)+1) * ∑ i, (a i)^2 * energy t (φ i) := by
  let f := fun i z => (a i)^2 * loss t (φ i) z
  have hf (i) (_ : i ∈ univ) : Integrable (f i) (volume.prod volume) :=
    (hj i).const_mul _
  have hb := (integrable_finsetSum _ hf).const_mul (2*((d:ℝ)+1))
  have he : ∀ᵐ z ∂(volume.prod volume), loss t (field φ a) z ≤
        2*((d:ℝ)+1) * ∑ i, f i z := by
    filter_upwards [NonLocalLib.Kernel.JumpSpace.endpoints hφ] with z hz
    exact loss_bound t a z hz.1 hz.2
  have hu : Measurable (field φ a) := by
    unfold field
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hm i)
  have hm' : Measurable (loss t (field φ a)) := by
    unfold loss
    fun_prop
  have hi : Integrable (loss t (field φ a)) (volume.prod volume) := by
    refine hb.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [he] with z hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (loss_pos ..)] using hz
  refine ⟨hi,(integral_mono_ae hi hb he).trans_eq ?_⟩
  rw [integral_const_mul,integral_finsetSum _ hf]
  simp only [f,integral_const_mul,energy]

#print axioms nodal_difference
#print axioms diagonal_upper

end NonLocalLib.Application.N11.Critical
