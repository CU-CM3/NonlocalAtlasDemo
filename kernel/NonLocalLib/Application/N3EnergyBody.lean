module

public import NonLocalLib.Application.N3EnergyProfile
public import NonLocalLib.Kernel.NeumannForm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Physical mixed energy space

Tao, Tian and Du (2017), pp. 289–292, (24)–(25).
Use both endpoints of every bond in the material body.
The extension outside it is immaterial. A Lipschitz function
on the body has finite energy even if the profile has
infinite first moment. No equation is imposed at x = 0.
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

variable {δ : ℝ} {k z : ℝ → ℝ}

def body (δ : ℝ) := Icc (0:ℝ) (1+δ)

def restrictBody (δ : ℝ) (z : ℝ → ℝ) := (body δ).indicator z

theorem body_meas (δ : ℝ) : MeasurableSet (body δ) := measurableSet_Icc

theorem body_subset (hd : δ ≤ 1) : body δ ⊆ Icc (0:ℝ) 2 :=
  Icc_subset_Icc le_rfl (by linarith)

theorem left_subset (hd : 0 < δ) : L ⊆ body δ :=
  fun _ hx => ⟨hx.1,hx.2.le.trans (le_add_of_nonneg_right hd.le)⟩

theorem restrict_val (z : ℝ → ℝ) {x : ℝ} (hx : x ∈ body δ) :
    restrictBody δ z x = z x := indicator_of_mem hx _

/-- Lipschitz data are only required to be regular on the body. -/
structure BodyRegular (δ : ℝ) (z : ℝ → ℝ) : Prop where
  cont : ContinuousOn z (body δ)
  lip : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ body δ, ∀ y ∈ body δ, |z y-z x| ≤ M*|y-x|

theorem BodyRegular.square (h : BodyRegular δ z) : Square (restrictBody δ z) := by
  refine ⟨h.cont.measurable_piecewise continuous_zero.continuousOn (body_meas δ),?_⟩
  have e : (fun x => (restrictBody δ z x)^2) = (body δ).indicator (fun x => z x ^ 2) := by
    funext x
    simp only [restrictBody,indicator]
    split <;> simp
  rw [e]
  exact ((h.cont.pow 2).integrableOn_compact isCompact_Icc).integrable_indicator (body_meas _)

theorem BodyRegular.shift_bound (h : BodyRegular δ z) :
    ∃ C : ℝ, ∀ s, shift (body δ) (restrictBody δ z) s ≤ C * s^2 := by
  obtain ⟨M,_,hm⟩ := h.lip
  refine ⟨volume.real (body δ) * M^2,fun s => ?_⟩
  have i : Integrable ((body δ).indicator (fun _ => M^2*s^2)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator (body_meas _)
  unfold shift
  apply le_trans (integral_mono (h.square.integrable (body_meas _) s) i _)
  · rw [integral_indicator (body_meas _),setIntegral_const,smul_eq_mul,mul_assoc]
  intro x
  by_cases hx : x ∈ body δ
  · rw [indicator_of_mem hx]
    by_cases hy : x+s ∈ body δ
    · simp only [increment,hx,hy,and_self,↓reduceIte,restrict_val _ hx,restrict_val _ hy]
      have le := hm _ hx _ hy
      rw [add_sub_cancel_left] at le
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) le 2
    · simp only [increment,hy,and_false,↓reduceIte]
      simp only [zero_pow (by decide : 2 ≠ 0)]
      positivity
  · simp [increment,hx]

theorem BodyRegular.finite (h : BodyRegular δ z)
    (p : Profile ℝ k) (hd : 0 < δ) :
    FiniteEnergy (body δ) (restrictBody δ z) k δ := by
  obtain ⟨C,hc⟩ := h.shift_bound
  have m := (Neumann.weight_meas p δ).mul (h.square.meas_shift (body_meas δ))
  unfold FiniteEnergy
  simp only [finrank_self,Real.norm_eq_abs]
  apply ((Neumann.finite_moment p hd).const_mul C).mono' m.aestronglyMeasurable
  filter_upwards with s
  change ‖ReflectedLoad.weight k δ s * shift (body δ) (restrictBody δ z) s‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (Neumann.weight_nonneg p hd s) (shift_nonneg _ _ _))]
  exact (mul_le_mul_of_nonneg_left (hc s)
    (Neumann.weight_nonneg p hd s)).trans_eq (by unfold ReflectedLoad.moment;ring)

#print axioms BodyRegular.finite

end NonLocalLib.Application.N3.Mixed
