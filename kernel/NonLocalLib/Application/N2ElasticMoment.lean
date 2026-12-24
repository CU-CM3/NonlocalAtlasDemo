module

public import NonLocalLib.Application.N2ElasticLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N2 · Local elastic energy as the angular average of bond stretches

Evaluate the second and fourth moments on each pair of basis vectors.
The product of the means and the mean of the product are distinct.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module NonLocalLib.Kernel.Isotropic
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N2.Elastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

local notation "d" => (finrank ℝ E : ℝ)
local notation "b" => stdOrthonormalBasis ℝ E
local notation "I" => Fin (finrank ℝ E)

local notation "ν" => momentLaw E k

theorem probe_integrable (p : Profile E k) (i j : I) : Integrable (probe i j) ν := by
  let := moment_finite p
  exact (integrable_const (1:ℝ)).mono' (probe_measurable i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using probe_bound i j z)

theorem probe_mul_integrable (p : Profile E k) (i j l r : I) :
    Integrable (fun z => probe i j z * probe l r z) ν := by
  refine (probe_integrable p i j).norm.mono'
    ((probe_measurable i j).mul (probe_measurable l r)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Real.norm_eq_abs]; exact probe_bound l r z)

theorem probe_average (p : Profile E k) (i j : I) :
    (∫ z, probe i j z ∂ν) = if i = j then 1 else 0 := by
  rw [law_integral p, ← orthonormal_iff_ite.mp (b).orthonormal, ← second p]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z = 0
  · simp [hz]
  have h := norm_ne_zero_iff.mpr hz
  unfold probe
  field_simp

theorem probe_product (p : Profile E k) (i j l r : I) :
    (∫ z, probe i j z * probe l r z ∂ν) * (d + 2) =
      (if i = j then 1 else 0) * (if l = r then 1 else 0) +
      (if i = l then 1 else 0) * (if j = r then 1 else 0) +
      (if j = l then 1 else 0) * (if i = r then 1 else 0) := by
  rw [law_integral p]
  have g := p.fourth (b i) (b j) (b l) (b r)
  simp only [orthonormal_iff_ite.mp (b).orthonormal] at g
  rw [← g]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z = 0
  · simp [hz, four]
  have h := norm_ne_zero_iff.mpr hz
  unfold probe four
  field_simp

theorem stretch_average (p : Profile E k) (A : Mat E) :
    (∫ z, stretch A z ∂ν) = ∑ i, A i i := by
  unfold stretch
  have ha (i j : I) := (probe_integrable p i j).const_mul (A i j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ha i j]
  simp_rw [integral_finsetSum _ (fun j _ => ha _ j), integral_const_mul, probe_average p]
  simp [mul_ite]

theorem stretch_probe_integrable (p : Profile E k) (A : Mat E) (l r : I) :
    Integrable (fun z => stretch A z * probe l r z) ν := by
  simp only [stretch, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (probe_mul_integrable p i j l r).const_mul _

theorem stretch_probe (p : Profile E k) (A : Mat E) (l r : I) :
    (∫ z, stretch A z * probe l r z ∂ν) * (d + 2) =
      (∑ i, A i i) * (if l = r then 1 else 0) + A l r + A r l := by
  simp only [stretch, Finset.sum_mul, mul_assoc]
  have ha (i j : I) := (probe_mul_integrable p i j l r).const_mul (A i j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ha i j]
  simp_rw [integral_finsetSum _ (fun j _ => ha _ j), integral_const_mul,
    Finset.sum_mul, mul_assoc, probe_product p]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  simp [mul_ite]

theorem navier_eq [Nontrivial E] (p : Profile E k) (K α : ℝ) (A B : Mat E) :
    navier K α A B = (K - α / d) * (∫ z, stretch A z ∂ν) * (∫ z, stretch B z ∂ν) +
      α * (∫ z, stretch A z * stretch B z ∂ν) := by
  have avg : (∫ z, stretch B z ∂ν) =
      ∑ i, ∑ j, (if i = j then (1:ℝ) else 0) * B i j := by
    rw [stretch_average p]
    simp [ite_mul]
  have split (z : E) : stretch A z * stretch B z =
      ∑ i, ∑ j, (stretch A z * probe i j z) * B i j := by
    unfold stretch
    simp only [Finset.mul_sum, ← mul_assoc, mul_comm (B _ _)]
  have ha (i j : I) := (stretch_probe_integrable p A i j).mul_const (B i j)
  rw [avg]
  simp_rw [split]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ha i j]
  simp_rw [integral_finsetSum _ (fun j _ => ha _ j), integral_mul_const, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  unfold navier
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hd : 0 < d := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  rw [stretch_average p, (eq_div_iff (by positivity : d + 2 ≠ 0)).mpr (stretch_probe p A i j)]
  field_simp
  ring

#print axioms navier_eq

end NonLocalLib.Application.N2.Elastic
