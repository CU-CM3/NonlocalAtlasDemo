module
public import NonLocalLib.Kernel.TangentEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A mean derivative identifies the tangent for the entire weighted bond family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}

theorem along_mem [IsFiniteMeasure μ] (hg : MemLp G 2 (volume.restrict U)) (hq : ‖q‖ = 1) :
    MemLp (along q G) 2 (μ.prod (volume.restrict U)) := by
  refine (hg.comp_snd μ).mono ?_ (.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact along_bound hq G y)
  have h : AEStronglyMeasurable G (volume.restrict U) := hg.aestronglyMeasurable
  refine (along_meas q h.measurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (h.ae_eq_mk)] with y hy
  change G y.2 = h.mk G y.2 at hy
  unfold along
  rw [hy]

theorem tangent_small [IsFiniteMeasure (volume.restrict U)] (hj : Measurable J) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hw : Measurable w) (hi : Integrable w)
    (hg : MemLp G 2 (volume.restrict U)) (hq : ‖q‖ = 1)
    (hmean : ∀ᵐ x ∂volume.restrict U, Tendsto
      (fun r : ℝ => ⨍ y in ball x r, |w y-w x-⟪y-x,G x⟫| / r) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    Small ((bondMeasure d C J).prod (volume.restrict U))
      (fun n y => chord (transverse d) (δ n) w y - along q G y) := by
  let ν := bondMeasure d C J
  let : IsFiniteMeasure ν := weight_finite d hC hK fun r hr => (hJ r hr).2
  let F := fun n y => chord (transverse d) (δ n) w y - along q G y
  have hm (n) : AEStronglyMeasurable (F n) (ν.prod (volume.restrict U)) :=
    (chord_meas (transverse d) hw (δ n)).aestronglyMeasurable.sub
      (along_mem hg hq).aestronglyMeasurable
  refine ⟨hm,?_⟩
  let A := fun n (x : Body d) => ∫ ξ, clipped (F n (ξ,x)) ∂ν
  have hA : Tendsto (fun n => ∫ x in U, A n x) atTop (𝓝 (∫ _x in U, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ν.real univ)
      (fun n => (clip_int (hm n)).integral_prod_right.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      refine .of_forall fun x => ?_
      refine (norm_integral_le_of_norm_le (integrable_const (μ := ν) (1:ℝ))
        (.of_forall fun ξ => ?_)).trans (by simp)
      rw [Real.norm_of_nonneg (clipped_nonneg _)]
      exact min_le_left _ _
    filter_upwards [hmean] with x hx
    have ht' : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hd⟩
    have hl := ((hx.comp ht').const_mul (volume.real (ball (0:Body d) 1))).const_mul (C*K)
    rw [mul_zero,mul_zero] at hl
    exact squeeze_zero (fun n => integral_nonneg fun _ => clipped_nonneg _)
      (fun n => tangent_estimate hj hC hJ (hd n) hi G q x) hl
  rw [integral_zero] at hA
  exact hA.congr' (.of_forall fun n => (integral_prod_symm _ (clip_int (hm n))).symm)

#print axioms along_mem
#print axioms tangent_small

end NonLocalLib.Kernel.BondPassage
