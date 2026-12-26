module

public import NonLocalLib.Application.H9ContinueVolterraIdentity
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Continuous extension with the prescribed initial data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

variable {K : ℝ → E →L[ℂ] E} {D : ℝ → E}

theorem duhamel_cont (hc : Continuous K) (hz : ∀ r ≤ 0, K r = 0)
    (hD : IntegrableOn D (Ioo 0 T)) : ContinuousOn (duhamel K D) (Icc 0 T) := by
  let L := fun t => ∫ r in Ioo 0 T, K (t-r) (D r)
  have he : EqOn (duhamel K D) L (Icc 0 T) := by
    intro t ht
    let f := fun r => K (t-r) (D r)
    have hg : (∫ r in Ioo 0 T, (Set.Ioo 0 t).indicator f r) = duhamel K D t := by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl ht.2)]
      rfl
    rw [← hg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    by_cases h : r < t
    · exact indicator_of_mem (show r ∈ Ioo 0 t from ⟨hr.1,h⟩) f
    rw [indicator_of_notMem (show r ∉ Set.Ioo 0 t from fun hh => h hh.2)]
    dsimp only
    rw [hz _ (sub_nonpos.mpr (le_of_not_gt h))]
    rfl
  refine ContinuousOn.congr ?_ he
  intro t ht
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  unfold ContinuousWithinAt L
  refine tendsto_integral_filter_of_dominated_convergence (fun r => C * ‖D r‖)
    ?_ ?_ (hD.norm.const_mul C) ?_
  · filter_upwards with x
    exact (duhamel_int (t := T) (K := fun r => K (x-T+r))
      (hc.comp (continuous_const.add continuous_id)) hD).aestronglyMeasurable.congr
        (Eventually.of_forall (fun s => by dsimp only; rw [show x-T+(T-s)=x-s by ring]))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    have hh : x-r ∈ Icc (-T) T := ⟨by linarith [hx.1,hr.2],by linarith [hx.2,hr.1]⟩
    exact ((K (x-r)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC _ hh) (norm_nonneg _))
  · filter_upwards with r
    exact (((hc.comp (continuous_id.sub continuous_const)).clm_apply
      continuous_const).continuousWithinAt (x := t) (s := Icc 0 T))

variable [CompleteSpace E] {Y : ℕ → ℝ → E}

theorem forced_cont (h : Stable k α cfl β θ) (hm : sectorial M) (hn : 1 ≤ m)
    (hD : IntegrableOn (Y m) (Ioo 0 T)) (Av Ab : E) :
    ContinuousOn (forced M m α Av Ab Y) (Icc 0 T) := by
  have hc (i : ℕ) (hi : 1 ≤ i) (x : E) : Continuous (fun r => impulse M i α r x) :=
    (impulse_cont h hm hi).clm_apply continuous_const
  have hs : Continuous (fun r => ∑ i ∈ range m, impulse M (i+1) α r (Y i 0)) :=
    continuous_finsetSum _ (fun i _ => hc _ (by omega) _)
  exact (((hc 1 le_rfl Av).add (hc 2 (by decide) Ab)).add hs).continuousOn.add
    (duhamel_cont (impulse_cont h hm hn) (fun _ ht => impulse_causal h hm hn ht) hD)

theorem forced_zero (h : Stable k α cfl β θ) (hm : sectorial M)
    (Av Ab : E) (Y : ℕ → ℝ → E) (m : ℕ) :
    forced M m α Av Ab Y 0 = 0 := by
  have he (i : ℕ) : impulse M (i+1) α 0 = 0 := impulse_causal h hm (Nat.succ_pos i) le_rfl
  rw [forced,he 0,he 1]
  simp [he,duhamel]

#print axioms forced_cont
#print axioms forced_zero

end NonLocalLib.Application.H9Continue
