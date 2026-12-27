module

public import NonLocalLib.Application.E6CylinderEvolution
public import NonLocalLib.Application.E6VariationRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing pressure defects with a changing exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open E6Continue E6Continue.Spectral E6Continue.Spectral.Variation
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open E6EulerDefect (loss nn)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {m B : ℝ} {M : ℕ → ℝ}

theorem pointwise {u : ℕ → ℝ} {x : ℝ} (hm : 0 < m)
    (hp : ∀ n, 0 < M n) (ht : Tendsto M atTop (𝓝 m))
    (he : Tendsto (fun n => (u n-x)*(pressure (M n) (u n)-pressure (M n) x)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h₁ : x < x+δ := lt_add_of_pos_right _ hδ
  have h₂ : x-δ < x := sub_lt_self _ hδ
  have hc (r : ℝ) : Tendsto (fun n => pressure (M n) r) atTop (𝓝 (pressure m r)) :=
    pressure_limit hm ht tendsto_const_nhds
  have hu := he.eventually_lt (((hc (x+δ)).sub (hc x)).const_mul δ)
    (mul_pos hδ (sub_pos.mpr (pressure_strict hm h₁)))
  have hl := he.eventually_lt (((hc x).sub (hc (x-δ))).const_mul δ)
    (mul_pos hδ (sub_pos.mpr (pressure_strict hm h₂)))
  filter_upwards [hu,hl] with n hn hn'
  have h := pressure_strict (hp n)
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_contra! hh
    apply hn'.not_ge
    rw [show (u n-x)*(pressure (M n) (u n)-pressure (M n) x) =
      (x-u n)*(pressure (M n) x-pressure (M n) (u n)) by ring]
    exact mul_le_mul (by linarith only [hh])
      (sub_le_sub_left (h.monotone (by linarith only [hh] : u n ≤ x-δ)) _)
      (sub_nonneg.mpr (h h₂).le) (by linarith only [hh,hδ])
  by_contra! hh
  apply hn.not_ge
  exact mul_le_mul hh
    (sub_le_sub_right (h.monotone (by linarith only [hh] : x+δ ≤ u n)) _)
    (sub_nonneg.mpr (h h₁).le) (hδ.le.trans hh)

theorem subsequence {u : ℕ → Lp ℝ 1 ν} {f : Lp ℝ 1 ν}
    (hm : 0 < m) (hp : ∀ n, 0 < M n) (hM : Tendsto M atTop (𝓝 m))
    (hi : ∀ n, Integrable (loss (M n) (u n) f) ν)
    (ht : Tendsto (fun n => ∫ x, loss (M n) (u n) f x ∂ν) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, ∀ᵐ x ∂ν, Tendsto (fun n => u (s n) x) atTop (𝓝 (f x)) := by
  let g := fun n => (hi n).toL1 _
  have he (n : ℕ) : (g n : X → ℝ) =ᵐ[ν] loss (M n) (u n) f := (hi n).coeFn_toL1
  have hg : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      simp only [sub_zero,L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [he n] with x hx
      rw [hx,Real.norm_eq_abs,abs_of_nonneg (nn (hp n) _ _ _)]
  obtain ⟨s,hs',hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨s,?_⟩
  filter_upwards [hs,ae_all_iff.mpr he,Lp.coeFn_zero ℝ 1 ν] with x hx hx' hz
  rw [hz,Pi.zero_apply] at hx
  exact pointwise hm (fun i => hp (s i)) (hM.comp hs'.tendsto_atTop)
    (hx.congr' (Eventually.of_forall fun n => hx' (s n)))

end NonLocalLib.Application.E6Cylinder.Trajectories
