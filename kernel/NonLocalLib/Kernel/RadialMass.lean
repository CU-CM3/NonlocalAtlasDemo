module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A concentrating family with exact radial mass

The target is arbitrary, allowing both full and half sphere conventions
in the normalization. The diagonal of the associated interaction is set
to zero. Its value will never be used to integrate a singular function.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RadialMass

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

structure Family (d : ℕ) (D M : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  positive : ∀ ε, 0 < ε → ∀ r, 0 ≤ ρ ε r
  integrable : ∀ ε, 0 < ε → Integrable (ρ ε)
  support : ∀ ε, 0 < ε → tsupport (ρ ε) ⊆ Icc 0 D
  mass : ∀ ε, 0 < ε → ∫ r in Ioi (0 : ℝ), ρ ε r * r ^ (d-1) = M
  tail : ∀ δ, 0 < δ →
    Tendsto (fun ε => ∫ r in Ioi δ, ρ ε r * r ^ (d-1)) (𝓝[>] 0) (𝓝 0)

def moment (d : ℕ) (R : ℝ) := R^(2 + (d-1) + 1) / ((↑(2 + (d-1) : ℕ) : ℝ) + 1)

def profile (d : ℕ) (D M ε : ℝ) :=
  (Ioc 0 (min D ε)).indicator fun r => M / moment d (min D ε) * r ^ 2

variable {d : ℕ} {D M ε : ℝ}

theorem profile_support (d : ℕ) (D M ε : ℝ) :
    tsupport (profile d D M ε) ⊆ Icc 0 (min D ε) := by
  apply closure_minimal _ isClosed_Icc
  exact support_subset_iff'.mpr fun r h =>
    indicator_of_notMem (mt (fun h' => Ioc_subset_Icc_self h') h) _

theorem scaled (d : ℕ) (D M ε : ℝ) :
    (fun r => profile d D M ε r * r ^ (d-1)) =
      (Ioc 0 (min D ε)).indicator fun r => M / moment d (min D ε) * r^(2 + (d-1)) := by
  funext r
  by_cases h : r ∈ Ioc 0 (min D ε)
  · simp only [profile,indicator_of_mem h,pow_add,mul_assoc]
  simp [profile,h]

theorem profile_mass (d : ℕ) (hD : 0 < D) (M : ℝ) (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), profile d D M ε r * r ^ (d-1) = M := by
  have hR : 0 < min D ε := lt_min hD hε
  have hm : 0 < moment d (min D ε) := by unfold moment; positivity
  rw [scaled,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    integral_const_mul,← intervalIntegral.integral_of_le hR.le,integral_pow,
    zero_pow (by omega),sub_zero]
  exact div_mul_cancel₀ M hm.ne'

theorem profile_family (d : ℕ) (hD : 0 < D) (hM : 0 < M) :
    Family d D M (profile d D M) := by
  constructor
  · intro ε hε r
    apply indicator_nonneg
    intro s _
    unfold moment
    positivity
  · intro ε _
    rw [profile,integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro ε _
    exact (profile_support d D M ε).trans (Icc_subset_Icc le_rfl (min_le_left _ _))
  · exact fun _ h => profile_mass d hD M h
  intro δ hδ
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε hε
  rw [scaled,setIntegral_indicator measurableSet_Ioc]
  have he : Ioi δ ∩ Ioc 0 (min D ε) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun r h => not_lt_of_ge (h.2.2.trans (min_le_right _ _)) (lt_trans hε h.1)
  rw [he,setIntegral_empty]

end NonLocalLib.Kernel.RadialMass
