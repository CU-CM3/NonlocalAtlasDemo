module

public import NonLocalLib.Application.N2ElasticTensor
public import NonLocalLib.Application.N2ElasticMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N2 · Isotropic elasticity on fields with measurable coefficients

The radial moment law need not have bounded density. Separate the
finite family of angular probes from the products of square integrable
fields before exchanging integrations. The effective elastic constants
may vary measurably on the material domain.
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
local notation "X" => Lp ℝ 2 (volume : Measure E)

variable {Ω : Set E} {a : E → ℝ}

def atPoint (A : Tensor E) (x : E) : Mat E := fun i j => A i j x

theorem angular_ae (A : Tensor E) (z : E) :
    ⇑(angular A z) =ᵐ[volume] fun x => stretch (atPoint A x) z := by
  let W := fun i j => probe i j z • A i j
  have row (i : I) : ∀ᵐ x ∂volume, (∑ j, W i j) x =
      ∑ j, A i j x * probe i j z := by
    have H : ∀ᵐ x ∂volume, ∀ j, W i j x = probe i j z * A i j x :=
      ae_all_iff.mpr fun j => Lp.coeFn_smul (probe i j z) (A i j)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (W i),H] with x hx h
    rw [hx,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (h j).trans (mul_comm ..)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, W i j),
    ae_all_iff.mpr row] with x hx h
  change (∑ i, ∑ j, W i j) x = _
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

theorem angular_mean (p : Profile E k) (A : Tensor E) :
    (∫ z, angular A z ∂ν) = ∑ i, A i i := by
  have ha (i j : I) := (probe_integrable p i j).smul_const (A i j)
  unfold angular
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ha i j]
  simp_rw [integral_finsetSum _ (fun j _ => ha _ j), integral_smul_const, probe_average p]
  simp [ite_smul]

theorem mean_ae (p : Profile E k) (A : Tensor E) :
    ⇑(∫ z, angular A z ∂ν) =ᵐ[volume] fun x => ∫ z, stretch (atPoint A x) z ∂ν := by
  rw [angular_mean p]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => A i i)] with x hx
  rw [hx, Finset.sum_apply, stretch_average p]
  rfl

theorem weight_integrable (s : MeasurableSet Ω) (m : Measurable a)
    (h : ∃ C : ℝ, ∀ x ∈ Ω, |a x| ≤ C) (f g : X) :
    Integrable (fun x => a x * (f x * g x)) (volume.restrict Ω) := by
  obtain ⟨C,hC⟩ := h
  have fg : Integrable (fun x => f x * g x) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  exact fg.restrict.bdd_mul m.aestronglyMeasurable
    ((ae_restrict_mem s).mono fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx)

theorem weight_pair (s : MeasurableSet Ω) (m : Measurable a)
    (h : ∃ C : ℝ, ∀ x ∈ Ω, |a x| ≤ C) (f g : X) (u v : E → ℝ)
    (hu : ⇑f =ᵐ[volume] u) (hv : ⇑g =ᵐ[volume] v) :
    ⟪f,material Ω a g⟫ = ∫ x in Ω, a x * (u x * v x) := by
  rw [L2.inner_def, ← integral_indicator s]
  apply integral_congr_ae
  filter_upwards [hu, hv, material_ae s m h g] with x hx hy hz
  rw [Real.inner_apply, hz, hx]
  by_cases hi : x ∈ Ω
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi,hy]
    ring
  simp [hi]

theorem elastic_product (p : Profile E k) (s : MeasurableSet Ω) (m : Measurable a)
    (h : ∃ C : ℝ, ∀ x ∈ Ω, |a x| ≤ C) (A B : Tensor E) :
    Integrable (Function.uncurry fun (x z : E) =>
      a x * (stretch (atPoint A x) z * stretch (atPoint B x) z))
      ((volume.restrict Ω).prod ν) := by
  simp only [atPoint, stretch, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  refine ((weight_integrable s m h (A i j) (B l r)).mul_prod
    (probe_mul_integrable p i j l r)).congr ?_
  filter_upwards with x
  ring

-- claim: N2-theorem-4-5@2
/-- The local elastic form in the revised full-neighborhood problem.
For arbitrary L² derivative tensors, the physical Lamé form with
measurable bounded coefficients equals its angular integral. The
identity justifies the local coefficients without assuming any
smoothness of the moduli or any extra moment at the origin. -/
theorem navier_integral [Nontrivial E] (p : Profile E k)
    (s : MeasurableSet Ω) (K α : E → ℝ) (km : Measurable K) (am : Measurable α)
    (kh : ∃ C : ℝ, ∀ x ∈ Ω, |K x| ≤ C) (ah : ∃ C : ℝ, ∀ x ∈ Ω, |α x| ≤ C)
    (A B : Tensor E) :
    (∫ x in Ω, navier (K x) (α x) (fun i j => A i j x) (fun i j => B i j x)) =
    ⟪∫ z, angular A z ∂ν, material Ω (fun x => K x - α x / d)
      (∫ z, angular B z ∂ν)⟫ + ∫ z, ⟪angular A z, material Ω α (angular B z)⟫ ∂ν := by
  let := moment_finite p
  let c := fun x => K x - α x / d
  have cm : Measurable c := km.sub (am.div_const _)
  have ch : ∃ C : ℝ, ∀ x ∈ Ω, |c x| ≤ C := by
    obtain ⟨L,hL⟩ := kh
    obtain ⟨M,hM⟩ := ah
    refine ⟨L + M / d, fun x hx => (abs_sub ..).trans ?_⟩
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (finrank ℝ E) : 0 ≤ d)]
    exact add_le_add (hL x hx) (div_le_div_of_nonneg_right (hM x hx) (by positivity))
  let V := fun (A : Tensor E) (x : E) => ∫ z, stretch (atPoint A x) z ∂ν
  let J := fun (x z : E) => α x * (stretch (atPoint A x) z * stretch (atPoint B x) z)
  have prod : Integrable (Function.uncurry J) ((volume.restrict Ω).prod ν) :=
    elastic_product p s am ah A B
  have innerEq (x : E) : navier (K x) (α x) (atPoint A x) (atPoint B x) =
      c x * (V A x * V B x) + ∫ z, J x z ∂ν := by
    unfold J V c
    rw [navier_eq p, integral_const_mul, mul_assoc]
  have h1 : Integrable (fun x => c x * (V A x * V B x)) (volume.restrict Ω) := by
    apply (weight_integrable s cm ch (∫ z, angular A z ∂ν) (∫ z, angular B z ∂ν)).congr
    apply ae_restrict_of_ae
    filter_upwards [mean_ae p A,mean_ae p B] with x ha hb
    rw [ha,hb]
  change (∫ x in Ω, navier (K x) (α x) (atPoint A x) (atPoint B x)) = _
  simp_rw [innerEq]
  have h2 : Integrable (fun x => ∫ z, J x z ∂ν) (volume.restrict Ω) := prod.integral_prod_left
  rw [integral_add h1 h2, integral_integral_swap (f := J) prod,
    weight_pair s cm ch _ _ _ _ (mean_ae p A) (mean_ae p B)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  exact (weight_pair s am ah _ _ _ _ (angular_ae A z) (angular_ae B z)).symm

#print axioms navier_integral

end NonLocalLib.Application.N2.Elastic
