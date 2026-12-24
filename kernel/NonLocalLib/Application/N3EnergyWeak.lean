module

public import NonLocalLib.Application.N3EnergyGap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Weak maximum comparison for the mixed problem

Tao, Tian and Du (2017), (24)–(26), (28)–(31).
An admissible positive-part test gives a uniform essential
supremum estimate for finite-energy weak solutions. Neither
continuity nor boundedness of the solution is assumed here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ a A σ : ℝ} {k v u du f g η : ℝ → ℝ}

/-- Variational interpretation of the physical problem.
The unknown and tests are extended by zero outside [0,1).
Bonds are counted only when both endpoints are in the body.
Both the spatial variable and the source are integrated
against Lebesgue measure on the physical interval. -/
structure WeakEquation (δ : ℝ) (k v F : ℝ → ℝ) : Prop extends ZeroTest δ k v where
  equation : ∀ η, ZeroTest δ k η →
    bilinear (body δ) k δ v η = ∫ x in J, η x * F x

theorem excess_zero (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hσ : |σ| = 1)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f))
    (he : ZeroTest δ k η)
    (hη : η = clipped σ v (restrictBody δ (comparison σ (amplitude A δ) u))) :
    ∀ᵐ x ∂μ, η x = 0 := by
  have q := kernel_radial p hd.1
  have cont : ContinuousOn f (body δ) :=
    fun x hx => (r.load x (body_subset hd.2 hx)).continuousAt.continuousWithinAt
  obtain ⟨i,j,es⟩ := paired_load q hd.1 first cont he.square
  obtain ⟨l,eb⟩ := bond_formula p hd.1 sol.toEnergyField he.toEnergyField
  let B := δ^2 * ∫ x in J, η x
  let R := increments (kernel k δ)
  let t := sourcePair a (restrictBody δ f) η
  have le : (∫ s, σ*t s + B*s^2 ∂R) ≤ ∫ s, σ*bond δ v η s ∂R := by
    apply integral_mono_ae ((j.const_mul σ).add (q.horizon.finite.const_mul B)) (l.const_mul σ)
    filter_upwards [q.horizon.range,i] with s hs hi
    exact gap_tested hd hA r hσ hs sol.square he hη hi
  unfold R t at le
  rw [integral_add (j.const_mul σ) (q.horizon.finite.const_mul B),integral_const_mul,
    integral_const_mul,integral_const_mul,q.horizon.unit,es,eb,sol.equation _ he] at le
  have nonneg : 0 ≤ᵐ[μ] η := Eventually.of_forall fun x => by rw [hη];exact clip_nonneg _
  have z : (∫ x in J, η x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nonneg)
    exact nonpos_of_mul_nonpos_right (by change B ≤ 0;linarith only [le]) (sq_pos_of_pos hd.1)
  exact (integral_eq_zero_iff_of_nonneg_ae nonneg
    (he.square.on_finite measure_Ioo_lt_top.ne)).mp z

theorem weak_side (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f)) (hσ : |σ| = 1) :
    ∀ᵐ x ∂μ, σ*(v x-u x) ≤ 8*amplitude A δ := by
  have hK : 0 ≤ amplitude A δ := by unfold amplitude;positivity
  have test := comparison_test p hd r hK σ sol.toZeroTest hu
  have h := excess_zero p hd first hA r hσ sol test rfl
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with x hx hx'
  have e := clip_zero.mp hx
  rw [restrict_val _ (left_subset hd.1 (Ioo_subset_Ico_self hx')),comparison] at e
  linarith only [e,mul_nonneg hK (barrier_positive hx'.1.le)]

/-- Both signs of the weak error, with no unspoken choice of
representative of the finite-energy solution. -/
theorem weak_error (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f)) :
    ∀ᵐ x ∂μ, |v x-u x| ≤ 8*(12*A+1)*δ^2 := by
  have b := weak_side p hd first hA r hu sol (σ := 1) (by norm_num)
  have c := weak_side p hd first hA r hu sol (σ := -1) (by norm_num)
  filter_upwards [b,c] with x h₁ h₂
  unfold amplitude at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

#print axioms excess_zero
#print axioms weak_error

end NonLocalLib.Application.N3.Mixed
