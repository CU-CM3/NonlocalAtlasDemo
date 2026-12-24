module

public import NonLocalLib.Application.N3EnergyPaired
public import NonLocalLib.Application.N3EnergyExcess
public import NonLocalLib.Application.N3EnergyParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A strict displacement inequality for the error

The mixed comparison uses the defect inequality at each
displacement. Pairing the two orientations before integration
lets the same proof treat singular profiles and nonzero flux.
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

variable {δ x s A σ a K : ℝ} {k v u du f g η : ℝ → ℝ}

def amplitude (A δ : ℝ) := (12*A+1)*δ^2

theorem comparison_identity (u f : ℝ → ℝ) (a σ K x s : ℝ) :
    σ*forcing a f x s + HalfRow.jump (comparison σ K u) x s =
      -σ*defect (removeSlope a u) f x s - K * cost x s := by
  unfold forcing comparison removeSlope defect cost HalfRow.jump
  split <;> ring

theorem comparison_gap (hd : δ ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (r : FluxData A a u du f g) (hσ : |σ| = 1)
    (hx : x ∈ J) (hs : s ∈ Icc 0 δ) :
    σ*forcing a (restrictBody δ f) x s + HalfRow.jump (comparison σ (amplitude A δ) u) x s ≤
      -(δ^2)*s^2 := by
  have h := relative (by positivity : 0 ≤ 2*A) (r.shift.regular hA hd.2) (Ioo_subset_Ico_self hx) hs
  have le := le_abs_self (-σ*defect (removeSlope a u) f x s)
  rw [abs_mul,abs_neg,hσ,one_mul] at le
  rw [forcing_restrict f a (left_subset hd.1 (Ioo_subset_Ico_self hx)) hs,comparison_identity]
  unfold amplitude
  linarith only [le,h,mul_le_mul_of_nonneg_left (cost_ge hx.1.le hs.1) (sq_nonneg δ)]

theorem gap_tested (hd : δ ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hσ : |σ| = 1) (hs : s ∈ Icc 0 δ)
    (hv : Square v) (he : ZeroTest δ k η)
    (hη : η = clipped σ v (restrictBody δ (comparison σ (amplitude A δ) u)))
    (i : Integrable (fun x => η x * forcing a (restrictBody δ f) x s) μ) :
    σ*sourcePair a (restrictBody δ f) η s + (δ^2 * ∫ x in J, η x) * s^2 ≤
      σ * bond δ v η s := by
  let z := comparison σ (amplitude A δ) u
  have sqr := (comparison_regular r hd.2 σ (amplitude A δ)).square
  obtain ⟨j,hb⟩ := jump_formula hd.1 hs sqr he
  have hz : 0 ≤ σ*bond δ v η s + bond δ (restrictBody δ z) η s := by
    rw [hη] at he ⊢
    exact bond_sign hv sqr he.square δ s
  rw [hb] at hz
  have m : Integrable η μ := he.square.on_finite measure_Ioo_lt_top.ne
  have test : σ*sourcePair a (restrictBody δ f) η s +
      (∫ x in J, η x * HalfRow.jump z x s) ≤
      -(δ^2)*s^2 * ∫ x in J, η x := by
    unfold sourcePair
    rw [← integral_const_mul,← integral_add (i.const_mul σ) j,← integral_const_mul]
    apply integral_mono_ae ((i.const_mul σ).add j) (m.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hy : 0 ≤ η x := by rw [hη]; exact clip_nonneg _
    change σ*(η x * forcing a (restrictBody δ f) x s) + η x * HalfRow.jump z x s ≤ -(δ^2)*s^2*η x
    have h := mul_le_mul_of_nonneg_right (comparison_gap hd hA r hσ hx hs) hy
    unfold z
    linarith only [h]
  linarith only [test,hz]

#print axioms comparison_gap
#print axioms gap_tested

end NonLocalLib.Application.N3.Mixed
