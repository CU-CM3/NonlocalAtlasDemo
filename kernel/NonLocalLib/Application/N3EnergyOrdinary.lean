module

public import NonLocalLib.Application.N3EnergyStrictRow
public import NonLocalLib.Application.N3EnergyCover
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Ordinary rows with no continuity or weak equation

Tao, Tian and Du (2017), (24)–(31). Use the actual
pointwise equation and its interior absolute integral.
The second condition follows automatically for every
finite-mass monotone kernel considered here.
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

variable {δ x A a σ : ℝ} {k z v u du f g : ℝ → ℝ}

theorem ordinary_side (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hi : MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (rows : FiniteRows δ (kernel k δ) v) (pair : Absolute (kernel k δ) v)
    (e : ∀ x ∈ J, action δ (kernel k δ) v x = load δ (kernel k δ) a f x)
    (hv : ∀ y ∈ Icc 1 (1+δ), v y = 0) (hσ : |σ| = 1) (hx : x ∈ J) :
    σ*(v x-u x) ≤ 8*amplitude A δ := by
  have q := kernel_radial p hd.1
  have hK : 0 ≤ amplitude A δ := by unfold amplitude;positivity
  let z := comparison σ (amplitude A δ) u
  let w (y : ℝ) := σ*v y + z y
  have reg := comparison_regular r hd.2 σ (amplitude A δ)
  have h : Absolute (kernel k δ) w := pair.combine (reg.absolute q hd.1 hi) σ
  have hc (y : ℝ) (hy : y ∈ Icc 1 (1+δ)) : w y ≤ 0 := by
    have t := comparison_out (v := fun _ => 0) hd.2 hK (fun _ _ => rfl) hu σ y
      (fun h => h.2.not_ge hy.1)
    rw [restrict_val _ (show y ∈ body δ from ⟨zero_le_one.trans hy.1,hy.2⟩)] at t
    unfold w z
    rw [hv _ hy]
    exact t
  have i : Internal (kernel k δ) w 0 (δ^2) := by
    apply internal_of_strict hd.1 _ hc
    intro y hy
    have j := combine_row σ 1 (rows y hy) (reg.rows q hd.1 hi y hy)
    simp only [one_mul,e y hy] at j
    exact ⟨j.1,j.2.le.trans (comparison_row_gap p hd hi hA r hσ hy)⟩
  have b := h.maximum i (sq_pos_of_pos hd.1) hx
  unfold w z comparison at b
  linarith only [b,mul_nonneg hK (barrier_positive hx.1.le)]

theorem ordinary_sup (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hi : MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (rows : FiniteRows δ (kernel k δ) v) (pair : Absolute (kernel k δ) v)
    (e : ∀ x ∈ J, action δ (kernel k δ) v x = load δ (kernel k δ) a f x)
    (hv : ∀ y ∈ Icc 1 (1+δ), v y = 0) :
    sSup ((fun x => |v x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  have b := ordinary_side p hd hi hA r hu rows pair e hv (σ := 1) (by norm_num) hx
  have c := ordinary_side p hd hi hA r hu rows pair e hv (σ := -1) (by norm_num) hx
  change |v x-u x| ≤ _
  unfold amplitude at b c
  rw [abs_le]
  constructor <;> linarith only [b,c]

#print axioms ordinary_sup

end NonLocalLib.Application.N3.Mixed
