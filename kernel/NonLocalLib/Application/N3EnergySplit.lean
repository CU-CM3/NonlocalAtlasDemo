module

public import NonLocalLib.Application.N3EnergyFarPair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The weak equation restricted to short displacements

The long bonds give a positive multiple of the current
value and an integral of a bounded measurable field. Both
coefficients are continuous on the open interval. The
original load and the long-bond contribution are kept
separate from the short-bond bilinear expression.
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

variable {k v F η : ℝ → ℝ} {M r δ : ℝ}

def localSource (δ : ℝ) (q : ℝ → ℝ≥0) (r : ℝ) (v F : ℝ → ℝ) :=
  fun x => F x + farValue δ q r v x

def reduced (v G P : ℝ → ℝ) := fun x => G x - P x * v x

/-- The law is written with an arbitrary continuous source G
and a positive continuous coefficient P. -/
structure NearLaw (δ : ℝ) (k v G P : ℝ → ℝ) (r : ℝ) : Prop where
  source : ContinuousOn G J
  multiplier : ContinuousOn P J
  lower : ∀ x ∈ J, 1/2 ≤ P x
  equation : ∀ η, ZeroTest δ k η →
    Integrable (fun x => η x * reduced v G P x) μ ∧
    (∫ s in Iio r, bond δ v η s ∂increments (kernel k δ)) =
      ∫ x in J, η x * reduced v G P x

theorem pair_load_integrable (he : Square η)
    (cont : ContinuousOn F J) (bound : ∃ B : ℝ, ∀ x ∈ J, |F x| ≤ B) :
    Integrable (fun x => η x * F x) μ := by
  obtain ⟨B,hB⟩ := bound
  have i : Integrable η μ := he.on_finite measure_Ioo_lt_top.ne
  have m : AEStronglyMeasurable F μ := cont.aestronglyMeasurable measurableSet_Ioo
  refine (i.norm.mul_const B).mono' (i.aestronglyMeasurable.mul m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul,Real.norm_eq_abs (F x)]
  exact mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)

theorem split_law (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (sol : WeakEquation δ k v F)
    (cont : ContinuousOn F J) (bound : ∃ B : ℝ, ∀ x ∈ J, |F x| ≤ B)
    (hv : ∀ x, |v x| ≤ M) (hr : 0 < r) (small : nearMass (kernel k δ) r ≤ 1/2) :
    NearLaw δ k v (localSource δ (kernel k δ) r v F) (coefficient δ (kernel k δ) r) r := by
  have q := kernel_radial p hd.1
  have d := kernel_antitone p hd.1 mono
  have i : IntegrableOn v (body δ) := sol.square.on_finite measure_Icc_lt_top.ne
  have j : IntegrableOn (fun _ => (1:ℝ)) (body δ) := integrableOn_const measure_Icc_lt_top.ne
  refine ⟨cont.add ((continuous_const.mul (averaged_continuous q d hr i)).continuousOn),
    (continuous_const.mul (averaged_continuous q d hr j)).continuousOn,
    fun x hx => coefficient_lower q d hr hx hd.2 small,fun η he => ?_⟩
  obtain ⟨a,b⟩ := bond_formula p hd.1 sol.toEnergyField he.toEnergyField
  obtain ⟨l,e⟩ := far_pair q d hr hd.1 sol.toZeroTest hv he
  have t := pair_load_integrable he.square cont bound
  have z : (fun x => η x * reduced v (localSource δ (kernel k δ) r v F)
      (coefficient δ (kernel k δ) r) x) =
      fun x => η x * F x - η x * (coefficient δ (kernel k δ) r x * v x -
        farValue δ (kernel k δ) r v x) := by
    funext x
    unfold reduced localSource
    ring
  rw [z,integral_sub t l,← e,← sol.equation η he,← b,
    ← compl_Ici,setIntegral_compl measurableSet_Ici a]
  exact ⟨t.sub l,rfl⟩

#print axioms split_law

end NonLocalLib.Application.N3.Mixed
